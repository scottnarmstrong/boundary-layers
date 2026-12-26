/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Fourier
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Synthesis of periodic Fourier series. AKMP L421–468 and PROOF §§7–8. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private theorem symbol_norm_le (z : Fin d → ℤ) (v : Point d) :
    ‖cellSymbol z v‖ ≤ (2 * Real.pi * cellWeight z) * ‖v‖ := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  unfold cellSymbol
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpi]
  have hw : ‖lattice z‖ ≤ cellWeight z := by unfold cellWeight; linarith
  calc
    _ ≤ (2 * Real.pi) * (‖lattice z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hpi
    _ ≤ (2 * Real.pi) * (cellWeight z * ‖v‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg v)) hpi
    _ = _ := (mul_assoc _ _ _).symm

private theorem mode_deriv (z : Fin d → ℤ)
    (a : ℂ) (x v : Point d) :
    fderiv ℝ (fun y => a * cellCharacter z y) x v =
      a * cellSymbol z v * cellCharacter z x := by
  rw [fderiv_const_mul ((TorusCharacterCalc.proof d z).1.1.differentiable (by simp) x), smul_apply,
    smul_eq_mul, (TorusCharacterCalc.proof d z).2.2, mul_assoc]

private theorem mode_iterated (z : Fin d → ℤ)
    (a : ℂ) (r : ℕ) (x : Point d) (v : Fin r → Point d) :
    iteratedFDeriv ℝ r (fun y => a * cellCharacter z y) x v =
      a * (∏ j, cellSymbol z (v j)) * cellCharacter z x := by
  have hs : ContDiff ℝ ∞ (fun y => a * cellCharacter z y) :=
    contDiff_const.mul (TorusCharacterCalc.proof d z).1.1
  induction r generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ r (fun y => a * cellCharacter z y)) x :=
      (hs.differentiable_iteratedFDeriv (ENat.natCast_lt_of_coe_top_le_withTop le_rfl r)).differentiableAt
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp_rw [ih]
    rw [mode_deriv, Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring

private theorem mode_iterated_bound
    (z : Fin d → ℤ) (a : ℂ) (r : ℕ) (x : Point d) :
    ‖iteratedFDeriv ℝ r (fun y => a * cellCharacter z y) x‖ ≤
      (2 * Real.pi) ^ r * (cellWeight z ^ r * ‖a‖) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by unfold cellWeight; positivity) fun v => ?_
  rw [mode_iterated, norm_mul, norm_mul, (TorusCharacterCalc.proof d z).2.1, mul_one, norm_prod]
  calc
    _ ≤ ‖a‖ * ∏ j, (2 * Real.pi * cellWeight z) * ‖v j‖ := by
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun j _ => norm_nonneg (cellSymbol z (v j)))
          (fun j _ => symbol_norm_le z (v j))) (norm_nonneg a)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_pow]; ring

private def wordDirections : (w : List (Fin d)) → Fin w.length → Point d
  | [], _ => 0
  | i :: w, v => Fin.cons (α := fun _ => Point d) (basis i) (wordDirections w) v

private theorem cellDerivs_eq_iterated {u : Point d → ℂ} (hu : ContDiff ℝ ∞ u)
    (w : List (Fin d)) (x : Point d) :
    cellDerivs w u x = iteratedFDeriv ℝ w.length u x (wordDirections w) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length u) x :=
      (hu.differentiable_iteratedFDeriv (ENat.natCast_lt_of_coe_top_le_withTop le_rfl w.length)).differentiableAt
    change fderiv ℝ (cellDerivs w u) x (basis i) =
      iteratedFDeriv ℝ (w.length + 1) u x (Fin.cons (α := fun _ => Point d) (basis i) (wordDirections w))
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_cons]
    exact congrArg (fun f : Point d → ℂ => fderiv ℝ f x (basis i)) (funext ih)

private theorem prod_wordDirections (z : Fin d → ℤ) (w : List (Fin d)) :
    (∏ j, cellSymbol z (wordDirections w j)) =
      (w.map (fun i => cellSymbol z (basis i))).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp [wordDirections, Fin.prod_univ_succ, ih]

private theorem average_character_pair
    (a : ℂ) (z j : Fin d → ℤ) :
    (∫ x, cellCharacter (-j) x * (a * cellCharacter z x) ∂torus d) =
      if z = j then a else 0 := by
  classical
  have hinner := (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) j z
  simp only [ContinuousMap.inner_toLp] at hinner
  change (∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier z x *
      starRingEnd ℂ (UnitAddTorus.mFourier j x)
      ∂Measure.pi (fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
        (if j = z then 1 else 0) at hinner
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi (fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    simp [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))]
  have hmap := (TorusQuotientMeasure.proof d).1
  let f : UnitAddTorus (Fin d) → ℂ :=
    fun x => a * (UnitAddTorus.mFourier z x * UnitAddTorus.mFourier (-j) x)
  have hf : Continuous f := continuous_const.mul
    ((UnitAddTorus.mFourier z).continuous.mul (UnitAddTorus.mFourier (-j)).continuous)
  calc
    _ = ∫ x, f (cellQuotient x) ∂torus d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by dsimp [f, cellCharacter]; ring
    _ = ∫ x, f x ∂volume := by
      rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable]
      rw [hmap.map_eq]
      exact hf.aestronglyMeasurable
    _ = _ := by
      simp only [f, UnitAddTorus.mFourier_neg]
      rw [integral_const_mul, hvol, hinner]
      by_cases h : z = j <;> simp [h, eq_comm]

private theorem synthesis_coeff
    (a : (Fin d → ℤ) → ℂ)
    (ha : Summable fun z => ‖a z‖) (j : Fin d → ℤ) :
    cellCoeff (fun x => ∑' z, a z * cellCharacter z x) j = a j := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  let f (z : Fin d → ℤ) (x : Point d) := cellCharacter (-j) x * (a z * cellCharacter z x)
  have hnorm (z : Fin d → ℤ) (x : Point d) : ‖f z x‖ = ‖a z‖ := by
    simp [f, (TorusCharacterCalc.proof d _).2.1 x]
  have hint (z : Fin d → ℤ) : Integrable (f z) (torus d) := by
    have hc : Continuous (f z) := (TorusCharacterCalc.proof d (-j)).1.1.continuous.mul
      (continuous_const.mul (TorusCharacterCalc.proof d z).1.1.continuous)
    exact Integrable.of_bound hc.aestronglyMeasurable ‖a z‖
      (Filter.Eventually.of_forall fun x => (hnorm z x).le)
  have hs : Summable (fun z => ∫ x, ‖f z x‖ ∂torus d) := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul] using ha
  have hsum := hasSum_integral_of_summable_integral_norm hint hs
  have hone : HasSum (fun z => ∫ x, f z x ∂torus d) (a j) := by
    classical
    simp only [f, average_character_pair]
    refine (hasSum_ite_eq j (a j)).congr_fun fun z => ?_
    by_cases h : z = j <;> simp [h]
  calc
    _ = ∫ x, (∑' z, f z x) ∂torus d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => tsum_mul_left.symm
    _ = a j := hsum.unique hone

/-- Rapidly decreasing modes give smooth periodic synthesis and termwise derivatives.
AKMP L445–463 and PROOF §§7–8. -/
public theorem TorusFourierSynthesis.proof : TorusFourierSynthesis.Stmt := by
  intro d a ha
  let f (z : Fin d → ℤ) (x : Point d) := a z * cellCharacter z x
  let v (r : ℕ) (z : Fin d → ℤ) := (2 * Real.pi) ^ r * (cellWeight z ^ r * ‖a z‖)
  have hf (z : Fin d → ℤ) : ContDiff ℝ ∞ (f z) := contDiff_const.mul (TorusCharacterCalc.proof d z).1.1
  have hv (r : ℕ) (_ : (r : ℕ∞) ≤ ⊤) : Summable (v r) := (ha r).mul_left _
  have hb (r : ℕ) (z : Fin d → ℤ) (x : Point d) (_ : (r : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ r (f z) x‖ ≤ v r z :=
    mode_iterated_bound z (a z) r x
  have hs : ContDiff ℝ ∞ (fun x => ∑' z, f z x) := contDiff_tsum hf hv hb
  refine ⟨⟨hs, ?_⟩, synthesis_coeff a (by simpa using ha 0), ?_⟩
  · intro x j
    change (∑' z, a z * cellCharacter z (x + lattice j)) = ∑' z, a z * cellCharacter z x
    simp_rw [(TorusCharacterCalc.proof d _).1.2 x j]
  · intro w x
    rw [cellDerivs_eq_iterated hs, iteratedFDeriv_tsum_apply hf hv hb (by simp)]
    let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Point d) ℂ
      (wordDirections w)
    have hi : Summable (fun z => iteratedFDeriv ℝ w.length (f z) x) :=
      (hv _ (by simp)).of_norm_bounded fun z => hb _ z x (by simp)
    have he := eval.hasSum hi.hasSum
    simpa only [eval, ContinuousMultilinearMap.apply_apply, f, mode_iterated,
      prod_wordDirections] using he

end BoundaryLayers
