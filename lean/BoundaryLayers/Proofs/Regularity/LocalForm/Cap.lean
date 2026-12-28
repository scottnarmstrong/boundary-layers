/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.CapCone
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Removing the hemisphere indicator for the local form. -/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The frame adjoint preserves the length of the tangent projection. -/
public theorem adjoint_norm_project {ν : Point (D + 1)}
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖ν‖ = 1)
    (he : ∀ y, ⟪ν, e y⟫ = 0) (n : Point (D + 1)) :
    ‖e.toContinuousLinearMap.adjoint n‖ = ‖project ν n‖ := by
  rw [← e.norm_map (e.toContinuousLinearMap.adjoint n)]
  congr 1
  have h := Series.cap_coordinates hν he n
  unfold project
  calc
    e (e.toContinuousLinearMap.adjoint n) =
        (⟪ν, n⟫ • ν + e (e.toContinuousLinearMap.adjoint n)) - ⟪ν, n⟫ • ν := by abel
    _ = _ := congrArg (fun z => z - ⟪ν, n⟫ • ν) h

/-- The smooth cutoff vanishes near the opposite cap and is one on the support of the positive cap. -/
public theorem capCone_smooth_indicator {ν n : Point (D + 1)}
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (hν : ‖ν‖ = 1) (hn : ‖n‖ = 1)
    (he : ∀ y, ⟪ν, e y⟫ = 0) {B : ℝ × Point D → V}
    (hB : ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → B z = 0) :
    capCone ν e B n =
      Real.smoothTransition (4 * ⟪ν, n⟫ - 2) • cone 0 B (e.toContinuousLinearMap.adjoint n) := by
  by_cases hpos : 0 < ⟪ν, n⟫
  · rw [capCone, ite_eq_left hpos]
    by_cases hh : (3 : ℝ) / 4 ≤ ⟪ν, n⟫
    · rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    let y := e.toContinuousLinearMap.adjoint n
    have hsum := Series.cap_coordinates hν he n
    have ho : ⟪⟪ν, n⟫ • ν, e y⟫ = 0 := by rw [real_inner_smul_left, he, mul_zero]
    have hsq := norm_add_sq_real (⟪ν, n⟫ • ν) (e y)
    change ⟪ν, n⟫ • ν + e y = n at hsum
    rw [hsum, hn, ho, mul_zero, add_zero, norm_smul, hν, mul_one,
      Real.norm_eq_abs, sq_abs, e.norm_map] at hsq
    have hrad : (1 : ℝ) / 2 ≤ ‖y‖ := by
      by_contra! hf
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr (le_of_not_ge hh)),
        mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hf.le)]
    have hy : y ≠ 0 := norm_pos_iff.mp (by linarith)
    have hz : cone 0 B y = 0 := by
      rw [cone, sub_zero, hB _ (Series.coneCoords_mem hy) hrad, smul_zero]
    change cone 0 B y = _ • cone 0 B y
    simp [hz]
  · rw [capCone, ite_eq_right hpos, Real.smoothTransition.zero_of_nonpos (by linarith [le_of_not_gt hpos]),
      zero_smul]

end BoundaryLayers.LocalForm
