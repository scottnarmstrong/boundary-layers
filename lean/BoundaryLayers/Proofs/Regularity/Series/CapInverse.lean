/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.CapGeometry

/-! Inverting cap coordinates for the series of cones. -/

open scoped RealInnerProductSpace

namespace BoundaryLayers.Series

variable {D : ℕ} {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}

/-- Coordinates along the pole and its tangent plane give the ambient vector. -/
public theorem cap_coordinates (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0)
    (n : Point (D + 1)) : ⟪ν, n⟫ • ν + e (e.toContinuousLinearMap.adjoint n) = n := by
  let T : (ℝ × Point D) →ₗ[ℝ] Point (D + 1) :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ν).coprod e.toLinearMap
  have hT (z : ℝ × Point D) : T z = z.1 • ν + e z.2 := rfl
  have hinner (z : ℝ × Point D) : ⟪ν, T z⟫ = z.1 := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν,
      he, add_zero, one_pow, mul_one]
  have hadjν : e.toContinuousLinearMap.adjoint ν = 0 := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact he y
  have hadj (z : ℝ × Point D) : e.toContinuousLinearMap.adjoint (T z) = z.2 := by
    rw [hT, map_add, map_smul, hadjν, smul_zero, zero_add]
    exact DFunLike.congr_fun e.adjoint_comp_self z.2
  have hinj : Function.Injective T := by
    intro x y h
    exact Prod.ext (by simpa only [hinner] using congrArg (inner ℝ ν) h)
      (by simpa only [hadj] using congrArg e.toContinuousLinearMap.adjoint h)
  have hdim : Module.finrank ℝ (ℝ × Point D) = Module.finrank ℝ (Point (D + 1)) := by
    simp [Module.finrank_prod, Point, add_comm]
  obtain ⟨z, rfl⟩ := (T.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj n
  rw [hinner, hadj, hT]

/-- The adjoint chart is inverse to the cap parametrization on the positive hemisphere. -/
public theorem capPoint_adjoint (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0)
    {n : Point (D + 1)} (hn : ‖n‖ = 1) (hnν : 0 < ⟪ν, n⟫) :
    capPoint ν e (e.toContinuousLinearMap.adjoint n) = n := by
  let y := e.toContinuousLinearMap.adjoint n
  let a := ⟪ν, n⟫
  have hsum : a • ν + e y = n := cap_coordinates hν he n
  have ho : ⟪a • ν, e y⟫ = 0 := by rw [real_inner_smul_left, he, mul_zero]
  have hsq : a ^ 2 + ‖y‖ ^ 2 = 1 := by
    have h := norm_add_sq_real (a • ν) (e y)
    rw [hsum, hn, ho, mul_zero, add_zero, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs, e.norm_map] at h
    linarith
  have ha : 0 ≤ a := hnν.le
  rw [capPoint, show (e.toContinuousLinearMap.adjoint n) = y from rfl,
    show 1 - ‖y‖ ^ 2 = a ^ 2 by linarith, Real.sqrt_sq ha, hsum]

/-- The tangential radius of a unit point is at most its distance from the pole. -/
public theorem adjoint_norm_le_dist (he : ∀ y, ⟪ν, e y⟫ = 0) (n : Point (D + 1)) :
    ‖e.toContinuousLinearMap.adjoint n‖ ≤ ‖n - ν‖ := by
  have h0 : e.toContinuousLinearMap.adjoint ν = 0 := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact he y
  have h := e.toContinuousLinearMap.adjoint.le_opNorm (n - ν)
  rw [map_sub, h0, sub_zero, ContinuousLinearMap.adjoint.norm_map] at h
  refine h.trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (e.toContinuousLinearMap.opNorm_le_bound
    zero_le_one fun x => by rw [LinearIsometry.coe_toContinuousLinearMap, e.norm_map, one_mul]))

end BoundaryLayers.Series
