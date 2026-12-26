/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/-
Portions adapted from KAM-dev, KAM/Strip/Averages.lean.
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BoundaryLayers.Statements.Cell.Torus
public import BoundaryLayers.Statements.Cell.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace BoundaryLayers

private def cellSlice {n : ℕ} (i : Fin (n + 1)) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ Point (n + 1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

/-- The coordinate split preserves volume and takes the product box to the cell.
The half-open cell convention is the one in SZ17 L164–174. -/
private theorem cellSlice_measure {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (cellSlice i)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod
        (volume.restrict {y : Fin n → ℝ | ∀ j, y j ∈ Ico (0 : ℝ) 1}))
      (torus (n + 1)) := by
  have hvol : MeasurePreserving (cellSlice i) :=
    (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hbox : cellSlice i ⁻¹' cell (n + 1) =
      Ico (0 : ℝ) 1 ×ˢ {y : Fin n → ℝ | ∀ j, y j ∈ Ico (0 : ℝ) 1} := by
    ext p
    change (∀ j, i.insertNth (α := fun _ => ℝ) p.1 p.2 j ∈ Ico (0 : ℝ) 1) ↔
      p.1 ∈ Ico (0 : ℝ) 1 ∧ ∀ j, p.2 j ∈ Ico (0 : ℝ) 1
    rw [i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hcell : MeasurableSet (cell (n + 1)) := by
    rw [show cell (n + 1) = ⋂ j : Fin (n + 1), {x : Point (n + 1) |
      x j ∈ Ico (0 : ℝ) 1} by ext x; simp [cell]]
    exact
      MeasurableSet.iInter fun j =>
        measurableSet_Ico.preimage
          ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) j).measurable)
  simpa only [torus, hbox, Measure.volume_eq_prod, Measure.prod_restrict] using
    hvol.restrict_preimage hcell

/-- The sliced derivative integrates to the difference across opposite cell faces.
The faces agree by period one (SZ17 L164–174). -/
private theorem slice_deriv_integral {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Point d → E} (hu : TorusSmooth u) (i : Fin d) (q : Point d) :
    (∫ t in Ico (0 : ℝ) 1, derivCoord i u (q + t • basis i)) = 0 := by
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => u (q + s • basis i))
      (derivCoord i u (q + t • basis i)) t := by
    have hline : HasDerivAt (fun s : ℝ => q + s • basis i) (basis i) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (basis i)).const_add q
    exact ((hu.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
  have hcont : Continuous (fun t : ℝ => derivCoord i u (q + t • basis i)) :=
    ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hlattice : lattice (fun j => if j = i then 1 else 0) = basis i := by
    ext j
    by_cases h : j = i <;> simp [lattice, vec, basis, h]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 1)]
  simpa only [one_smul, zero_smul, add_zero, sub_eq_zero, hlattice] using
    hu.2 q (fun j => if j = i then 1 else 0)

private theorem cellSlice_line {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    cellSlice i (t, y) = cellSlice i (0, y) + t • basis i := by
  ext j
  change i.insertNth (α := fun _ => ℝ) t y j =
    i.insertNth (α := fun _ => ℝ) 0 y j + t * (basis i) j
  rcases i.eq_self_or_eq_succAbove j with h | ⟨k, h⟩
  · subst j
    simp [basis]
  · subst j
    simp [basis, Fin.succAbove_ne]

/-- Averaging a coordinate derivative on the period-one cell gives zero.
Adapted from KAM-dev, `KAM/Strip/Averages.lean`, `torusAverage_coordinate_eq_zero`
(Scott Armstrong and Zohar Komargodski, Apache-2.0). The Euclidean cell uses
the conventions of SZ17 L164–174 and SZ16 L162–164. -/
public theorem TorusAverageDeriv.of_inputs.{u} (hSmooth : TorusSmoothData.Stmt.{u}) :
    TorusAverageDeriv.Stmt.{u} := by
  intro d E _ _ _ u hu i
  have hint : Integrable (derivCoord i u) (torus d) :=
    ((hSmooth d u hu).1 [i]).2
  refine ⟨hint, ?_⟩
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := cellSlice i
    have hm := cellSlice_measure i
    have hp := (hm.integrable_comp_emb e.measurableEmbedding).2 hint
    change Integrable (fun p => derivCoord i u (cellSlice i p)) _ at hp
    rw [average, ← hm.integral_comp e.measurableEmbedding, integral_prod_symm _ hp]
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun y => by
      simp_rw [show (fun t => derivCoord i u (cellSlice i (t, y))) =
        (fun t => derivCoord i u (cellSlice i (0, y) + t • basis i)) from
          funext fun t => congrArg (derivCoord i u) (cellSlice_line i y t)]
      exact slice_deriv_integral hu i (cellSlice i (0, y))

private theorem torusSmooth_inner {d m : ℕ} {u v : Field d m}
    (hu : TorusSmooth u) (hv : TorusSmooth v) :
    TorusSmooth (fun x => inner ℝ (u x) (v x)) :=
  ⟨hu.1.inner ℝ hv.1, fun x z => by simp only [hu.2 x z, hv.2 x z]⟩

/-- The periodic product rule gives the cell integration by parts used for
the periodic corrector equation in SZ17 L497–503. -/
public theorem TorusInnerIBP.of_inputs (hSmooth : TorusSmoothData.Stmt.{0}) :
    TorusInnerIBP.Stmt := by
  intro d m u v hu hv i
  have hu' : TorusSmooth (derivCoord i u) := ((hSmooth d u hu).1 [i]).1
  have hv' : TorusSmooth (derivCoord i v) := ((hSmooth d v hv).1 [i]).1
  have hleft : Integrable (fun x => inner ℝ (derivCoord i u x) (v x)) (torus d) :=
    ((hSmooth d _ (torusSmooth_inner hu' hv)).1 []).2
  have hright : Integrable (fun x => inner ℝ (u x) (derivCoord i v x)) (torus d) :=
    ((hSmooth d _ (torusSmooth_inner hu hv')).1 []).2
  have hderiv : derivCoord i (fun x => inner ℝ (u x) (v x)) =
      (fun x => inner ℝ (derivCoord i u x) (v x)) +
      (fun x => inner ℝ (u x) (derivCoord i v x)) := by
    funext x
    simpa only [derivCoord, Pi.add_apply, add_comm] using
      fderiv_inner_apply ℝ (hu.1.differentiable (by simp) x)
        (hv.1.differentiable (by simp) x) (basis i)
  have hzero := ((TorusAverageDeriv.of_inputs hSmooth) d _
    (torusSmooth_inner hu hv) i).2
  simp only [average, hderiv, Pi.add_apply, integral_add hleft hright] at hzero
  exact ⟨hleft, hright, eq_neg_of_add_eq_zero_left hzero⟩

private theorem cellCharacter_exp {d : ℕ} (z : Fin d → ℤ) (x : Point d) :
    cellCharacter z x = Complex.exp (cellSymbol z x) := by
  change (∏ j, fourier (z j) (x j : UnitAddCircle)) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  simp only [cellSymbol, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    lattice, vec, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cellCharacter_periodic {d : ℕ} (z : Fin d → ℤ) :
    Periodic (cellCharacter z) := by
  intro x w
  have hq : cellQuotient (x + lattice w) = cellQuotient x := by
    funext j
    change ((x j + (w j : ℝ) : ℝ) : UnitAddCircle) = (x j : UnitAddCircle)
    have hw : ((w j : ℝ) : UnitAddCircle) = 0 := by
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨w j, by simp [zsmul_eq_mul]⟩
    rw [AddCircle.coe_add, hw, add_zero]
  exact congrArg (UnitAddTorus.mFourier z) hq

/-- Character calculus for the Fourier step at AKMP L444–458, with the
(2π) factor for the period-one convention of SZ17 L164–174. -/
public theorem TorusCharacterCalc.proof : TorusCharacterCalc.Stmt := by
  intro d z
  let phase : Point d →L[ℝ] ℂ :=
    (innerSL ℝ (lattice z)).smulRight ((2 * Real.pi : ℝ) • Complex.I)
  have hphase (x : Point d) : phase x = cellSymbol z x := by
    simp only [phase, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      cellSymbol, Complex.real_smul, Complex.ofReal_mul]
    ring
  have hexp : cellCharacter z = fun x => Complex.exp (phase x) :=
    funext fun x => by rw [cellCharacter_exp, hphase]
  refine ⟨⟨?_, cellCharacter_periodic z⟩, ?_, ?_⟩
  · rw [hexp]
    exact phase.contDiff.cexp
  · intro x
    rw [cellCharacter_exp]
    exact Complex.norm_exp_ofReal_mul_I _
  · intro x v
    rw [hexp, (phase.hasFDerivAt.cexp (x := x)).fderiv]
    simp only [smul_apply, smul_eq_mul, hphase, mul_comm]

end BoundaryLayers
