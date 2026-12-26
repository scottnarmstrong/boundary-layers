/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Profiles
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open MeasureTheory Set

namespace BoundaryLayers

-- Coordinate split from BoundaryLayers/Proofs/Cell/PeriodicParts/PeriodicParts.lean
-- in this repository.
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

private theorem slice_mass (n : ℕ) :
    (volume.restrict {y : Fin n → ℝ | ∀ j, y j ∈ Ico (0 : ℝ) 1}) univ = 1 := by
  have hbox : {y : Fin n → ℝ | ∀ j, y j ∈ Ico (0 : ℝ) 1} =
      univ.pi (fun _ : Fin n => Ico (0 : ℝ) 1) := by
    ext y
    simp
  rw [hbox]
  simp [Measure.restrict_apply, Real.volume_pi_Ico]

/-- The coordinate marginal on the unit cell, as used in NOTE §7. -/
public theorem KinkCoordinateAverage.proof : KinkCoordinateAverage.Stmt := by
  intro d i f hf
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := cellSlice i
    let ν : Measure (Fin n → ℝ) :=
      volume.restrict {y : Fin n → ℝ | ∀ j, y j ∈ Ico (0 : ℝ) 1}
    have hmass : ν univ = 1 := slice_mass n
    let : IsFiniteMeasure ν := ⟨hmass ▸ ENNReal.one_lt_top⟩
    have hm := cellSlice_measure i
    change MeasurePreserving e ((volume.restrict (Ico (0 : ℝ) 1)).prod ν) _ at hm
    have he (p : ℝ × (Fin n → ℝ)) : e p i = p.1 := by
      change i.insertNth (α := fun _ => ℝ) p.1 p.2 i = p.1
      simp
    have hi : Integrable f (volume.restrict (Ico (0 : ℝ) 1)) :=
      (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
    have hp := hi.comp_fst ν
    refine ⟨(hm.integrable_comp_emb e.measurableEmbedding).1 ?_, ?_⟩
    · change Integrable (fun p => f (e p i)) _
      simpa only [he] using hp
    · rw [average, ← hm.integral_comp e.measurableEmbedding]
      simp only [he]
      rw [integral_fun_fst, measureReal_def, hmass, ENNReal.toReal_one, one_smul,
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private theorem phase_integral (f : ℝ → ℝ) :
    (∫ r in (0 : ℝ)..1, f (2 * Real.pi * r)) =
      (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
  have h : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  simpa only [mul_zero, mul_one, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f h

/-- The elementary trigonometric averages used in NOTE §7, by the interval FTC formulas. -/
public theorem KinkTrigAverage.proof : KinkTrigAverage.Stmt := by
  intro d i
  have hs : Continuous Kink.sine := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hc : Continuous Kink.cosine := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(KinkCoordinateAverage.proof i Kink.sine hs).2]
    unfold Kink.sine
    rw [phase_integral Real.sin, integral_sin]
    simp
  · rw [(KinkCoordinateAverage.proof i Kink.cosine hc).2]
    unfold Kink.cosine
    rw [phase_integral Real.cos, integral_cos]
    simp
  · rw [(KinkCoordinateAverage.proof i (fun r => Kink.sine r * Kink.cosine r) (hs.mul hc)).2]
    unfold Kink.sine Kink.cosine
    rw [phase_integral (fun u => Real.sin u * Real.cos u), integral_sin_mul_cos₁]
    simp
  · rw [(KinkCoordinateAverage.proof i (fun r => Kink.cosine r ^ 2) (hc.pow 2)).2]
    unfold Kink.cosine
    rw [phase_integral (fun u => Real.cos u ^ 2), integral_cos_sq]
    simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero,
      mul_zero, sub_zero, zero_add]
    field_simp [Real.pi_ne_zero]
  · rw [(KinkCoordinateAverage.proof i (fun r => Kink.sine r ^ 2) (hs.pow 2)).2]
    unfold Kink.sine
    rw [phase_integral (fun u => Real.sin u ^ 2), integral_sin_sq]
    simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero,
      zero_mul, sub_zero, zero_add]
    field_simp [Real.pi_ne_zero]

end BoundaryLayers
