/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Weighted slice duality, NOTE §6 and AKMP L444–468.
Parseval is applied to the period-one Fourier coefficients. -/

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

namespace BoundaryLayers

variable {d : ℕ} {ι : Type} [Fintype ι]

private def complexCoord (i : ι) : Vec ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : ι => ℝ) i)

private theorem coord_smooth {f : Point d → Vec ι} (hf : TorusSmooth f) (i : ι) :
    TorusSmooth (fun x => (f x i : ℂ)) :=
  ⟨(complexCoord i).contDiff.comp hf.1, fun x z => congrArg (complexCoord i) (hf.2 x z)⟩

private def haarProduct (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem haarProduct_volume (d : ℕ) : haarProduct d = volume := by
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  exact (by simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1)).symm)

local instance : IsFiniteMeasure (haarProduct d) := by
  rw [haarProduct_volume]
  infer_instance

private theorem cell_integral_pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : UnitAddTorus (Fin d) → F) (hh : Continuous h) :
    average (fun x => h (cellQuotient x)) = ∫ y, h y ∂haarProduct d := by
  have hm := (TorusQuotientMeasure.proof d).1
  rw [average, haarProduct_volume, ← hm.map_eq, integral_map hm.measurable.aemeasurable]
  rw [hm.map_eq]
  exact hh.aestronglyMeasurable

private theorem coeff_descend (f : Point d → ℂ) (F : C(UnitAddTorus (Fin d), ℂ))
    (hF : ∀ x, F (cellQuotient x) = f x) (k : PhaseMode d) :
    UnitAddTorus.mFourierCoeff (F.toLp 2 (haarProduct d) ℂ) k = cellCoeff f k := by
  refine (UnitAddTorus.mFourierCoeff_toLp F k).trans ?_
  simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul, cellCoeff, cellCharacter]
  change (∫ y, UnitAddTorus.mFourier (-k) y * F y ∂haarProduct d) = _
  simp_rw [← hF]
  exact (cell_integral_pullback _ ((UnitAddTorus.mFourier (-k)).continuous.mul F.continuous)).symm

private theorem scalar_parseval_pair (f g : Point d → ℝ)
    (hf : TorusSmooth (fun x => (f x : ℂ))) (hg : TorusSmooth (fun x => (g x : ℂ))) :
    HasSum (fun k => (star (cellCoeff (fun x => (f x : ℂ)) k) *
      cellCoeff (fun x => (g x : ℂ)) k).re) (average fun x => f x * g x) := by
  obtain ⟨F, hF⟩ := TorusContinuousDescend.proof d _ hf.1.continuous hf.2
  obtain ⟨G, hG⟩ := TorusContinuousDescend.proof d _ hg.1.continuous hg.2
  have hs := UnitAddTorus.hasSum_prod_mFourierCoeff (F.toLp 2 (haarProduct d) ℂ) (G.toLp 2 (haarProduct d) ℂ)
  have heq : (∫ t, star ((F.toLp 2 (haarProduct d) ℂ) t) * (G.toLp 2 (haarProduct d) ℂ) t ∂haarProduct d) =
      ((average (fun x => f x * g x) : ℝ) : ℂ) := by
    calc
      _ = ∫ t, star (F t) * G t ∂haarProduct d := by
        apply integral_congr_ae
        filter_upwards [F.coeFn_toAEEqFun (haarProduct d), G.coeFn_toAEEqFun (haarProduct d)] with y hy hz
        exact congrArg₂ (fun a b : ℂ => star a * b) hy hz
      _ = average (fun x => star (F (cellQuotient x)) * G (cellQuotient x)) :=
        (cell_integral_pullback _ (F.continuous.star.mul G.continuous)).symm
      _ = _ := by
        simp only [hF, hG, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, average,
          integral_complex_ofReal]
  change HasSum (fun k => star (UnitAddTorus.mFourierCoeff (F.toLp 2 (haarProduct d) ℂ) k) *
    UnitAddTorus.mFourierCoeff (G.toLp 2 (haarProduct d) ℂ) k)
    (∫ t, star ((F.toLp 2 (haarProduct d) ℂ) t) * (G.toLp 2 (haarProduct d) ℂ) t ∂haarProduct d) at hs
  rw [heq] at hs
  refine (Complex.reCLM.hasSum hs).congr_fun fun k => ?_
  rw [coeff_descend _ F hF, coeff_descend _ G hG]
  rfl

private theorem block_parseval_pair (f g : Point d → Vec ι) (hf : TorusSmooth f)
    (hg : TorusSmooth g) :
    HasSum (fun k => (inner ℂ (phaseSlice f k) (phaseSlice g k)).re) (phasePair f g) := by
  classical
  have h := hasSum_sum (s := Finset.univ) (fun i _ =>
    scalar_parseval_pair (fun x => f x i) (fun x => g x i) (coord_smooth hf i) (coord_smooth hg i))
  have heq (x : Point d) : inner ℝ (f x) (g x) = ∑ i, f x i * g x i := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hint (i : ι) : Integrable (fun x => f x i * g x i) (torus d) := by
    have hs : TorusSmooth (fun x => f x i * g x i) := by
      refine ⟨(((PiLp.proj 2 (fun _ : ι => ℝ) i).contDiff.comp hf.1).mul
        ((PiLp.proj 2 (fun _ : ι => ℝ) i).contDiff.comp hg.1)), ?_⟩
      intro x z
      dsimp only
      rw [hf.2 x z, hg.2 x z]
    exact ((TorusSmoothData.proof d _ hs).1 []).2
  have havg : phasePair f g = ∑ i, average (fun x => f x i * g x i) := by
    simp only [phasePair, heq, average]
    exact integral_finsetSum _ (fun i _ => hint i)
  rw [havg]
  refine h.congr_fun fun k => ?_
  simp [PiLp.inner_apply, RCLike.inner_apply, phaseSlice, mul_comm]

private theorem direction_smooth {g : Point d → Vec ι} (hg : TorusSmooth g) (a : Point d) :
    TorusSmooth (fun x => fderiv ℝ g x a) := by
  refine ⟨(hg.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro x z
  have ht : (fun y => g (y + lattice z)) = g := funext (fun y => hg.2 y z)
  change fderiv ℝ g (x + lattice z) a = fderiv ℝ g x a
  rw [← fderiv_comp_add_right (lattice z), ht]

private theorem direction_symbol (g : Point d → Vec ι) (hg : TorusSmooth g)
    (a : Point d) (k : PhaseMode d) :
    phaseSlice (fun x => fderiv ℝ g x a) k = cellSymbol k a • phaseSlice g k := by
  ext i
  have hd (x : Point d) : fderiv ℝ (fun y => (g y i : ℂ)) x a =
      (fderiv ℝ g x a i : ℂ) := by
    change fderiv ℝ (complexCoord i ∘ g) x a = complexCoord i (fderiv ℝ g x a)
    rw [fderiv_comp x (complexCoord i).differentiableAt (hg.1.differentiable (by simp) x),
      (complexCoord i).fderiv]
    rfl
  change cellCoeff (fun x => (fderiv ℝ g x a i : ℂ)) k =
    cellSymbol k a * cellCoeff (fun x => (g x i : ℂ)) k
  rw [← funext hd]
  exact TorusFourierDerivative.proof d _ (coord_smooth hg i) a k

private theorem symbol_bound (k : PhaseMode d) (a : Point d) :
    ‖cellSymbol k a‖ ≤ 2 * Real.pi * ‖a‖ * cellWeight k := by
  have hp : 0 ≤ 2 * Real.pi := by positivity
  unfold cellSymbol
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ (2 * Real.pi) * (‖lattice k‖ * ‖a‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hp
    _ ≤ _ := by unfold cellWeight; nlinarith [mul_nonneg hp (norm_nonneg a)]

private theorem weight_pos (s : ℤ) (k : PhaseMode d) : 0 < phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private theorem weight_cancel (s : ℤ) (k : PhaseMode d) :
    phaseWeight 1 s k * phaseWeight 1 (-s) k = 1 := by
  unfold phaseWeight
  rw [← zpow_add₀ (by positivity), add_neg_cancel, zpow_zero]

private theorem weight_derivative (s : ℤ) (k : PhaseMode d) :
    phaseWeight 1 (s+1) k * phaseWeight 1 (-s) k = cellWeight k := by
  unfold phaseWeight
  rw [← zpow_add₀ (by positivity), show s+1 + -s = 1 by omega, zpow_one, one_mul, cellWeight]

private theorem pairing_estimate {f h : Point d → Vec ι} (hf : TorusSmooth f) (hh : TorusSmooth h)
    (x y : PhaseSeq d (PhaseVec ι)) (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ k, ‖phaseSlice f k‖ * ‖phaseSlice h k‖ ≤ D * (‖x k‖ * ‖y k‖)) :
    |phasePair f h| ≤ D * ‖x‖ * ‖y‖ := by
  have hs := block_parseval_pair f h hf hh
  have hCS := lp.tsum_mul_le_mul_norm (p := 2) (q := 2) (by
    simpa using Real.HolderConjugate.two_two) x y
  have hbound (k : PhaseMode d) :
      ‖(inner ℂ (phaseSlice f k) (phaseSlice h k)).re‖ ≤ D * (‖x k‖ * ‖y k‖) := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (hb k))
  have hsum := hCS.1.mul_left D
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  rw [← hs.tsum_eq, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' k, ‖(inner ℂ (phaseSlice f k) (phaseSlice h k)).re‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, D * (‖x k‖ * ‖y k‖) := hn.tsum_le_tsum hbound hsum
    _ ≤ D * ‖x‖ * ‖y‖ := by
      rw [tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left hCS.2 hD

public theorem PhaseSlicePair.of_inputs (hSpectrum : PhaseSpectrumParseval.Stmt) :
    PhaseSlicePair.Stmt := by
  intro d s ι _
  refine ⟨2 * Real.pi, by positivity, ?_⟩
  intro f g hf hg
  obtain ⟨y, hy, hyn⟩ := (hSpectrum g hg).2.2 1 (-s) one_pos
  have hy' (k) : ‖y k‖ = phaseWeight 1 (-s) k * ‖phaseSlice g k‖ := by
    rw [hy k, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
  constructor
  · obtain ⟨x, hx, hxn⟩ := (hSpectrum f hf).2.2 1 s one_pos
    have hm (k) : ‖phaseSlice f k‖ * ‖phaseSlice g k‖ ≤ 1 * (‖x k‖ * ‖y k‖) := by
      rw [hx k, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos _ _), hy', one_mul]
      rw [mul_mul_mul_comm, weight_cancel, one_mul]
    simpa only [one_mul, hxn rfl, hyn rfl] using pairing_estimate hf hg x y 1 zero_le_one hm
  · intro a
    obtain ⟨x, hx, hxn⟩ := (hSpectrum f hf).2.2 1 (s+1) one_pos
    have hm (k) : ‖phaseSlice f k‖ * ‖phaseSlice (fun x => fderiv ℝ g x a) k‖ ≤
        (2 * Real.pi * ‖a‖) * (‖x k‖ * ‖y k‖) := by
      rw [direction_symbol g hg, norm_smul, hx k, norm_smul, Real.norm_eq_abs,
        abs_of_pos (weight_pos _ _), hy']
      calc
        _ ≤ ‖phaseSlice f k‖ * ((2 * Real.pi * ‖a‖ * cellWeight k) * ‖phaseSlice g k‖) := by
          gcongr
          exact symbol_bound k a
        _ = _ := by rw [← weight_derivative s k]; ring
    simpa only [hxn rfl, hyn rfl] using pairing_estimate hf (direction_smooth hg a) x y
      (2 * Real.pi * ‖a‖) (by positivity) hm

end BoundaryLayers
