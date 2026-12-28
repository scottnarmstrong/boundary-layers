/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Sphere
public import BoundaryLayers.Proofs.Regularity.Interpolation.Separation
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Cap coordinates for the series of cones. -/

open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace BoundaryLayers.Series

variable {D : ℕ}

/-- Primitive directions are unit vectors. -/
public theorem norm_direction {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k) :
    ‖direction k‖ = 1 := by
  have hne : lattice k ≠ 0 := by
    intro h
    apply hk.1
    funext i
    have hi := congrArg (fun v : Point (D + 1) => v i) h
    simpa [lattice, vec] using hi
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- The cap parametrization takes the unit ball into the sphere. -/
public theorem norm_capPoint {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) {y : Point D} (hy : ‖y‖ ≤ 1) :
    ‖capPoint ν e y‖ = 1 := by
  have hsq : 0 ≤ 1 - ‖y‖ ^ 2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg y) hy 2)
  have horth : ⟪√(1 - ‖y‖ ^ 2) • ν, e y⟫ = 0 := by rw [real_inner_smul_left, he, mul_zero]
  have h := norm_add_sq_real (√(1 - ‖y‖ ^ 2) • ν) (e y)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hν, mul_one,
    e.norm_map, horth, mul_zero, add_zero, Real.sq_sqrt hsq, sub_add_cancel] at h
  exact (sq_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (√(1 - ‖y‖ ^ 2) • ν + e y)])

/-- A point in cap coordinates is at distance at most twice its tangential radius from the pole. -/
public theorem dist_capPoint_le {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    (hν : ‖ν‖ = 1) {y : Point D} (hy : ‖y‖ ≤ 1) :
    ‖capPoint ν e y - ν‖ ≤ 2 * ‖y‖ := by
  have hsq : 0 ≤ 1 - ‖y‖ ^ 2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg y) hy 2)
  have h1 : √(1 - ‖y‖ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have h2 : 1 - ‖y‖ ≤ √(1 - ‖y‖ ^ 2) := by
    apply (Real.le_sqrt (sub_nonneg.mpr hy) hsq).mpr
    nlinarith [mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hy)]
  have hform : capPoint ν e y - ν = (√(1 - ‖y‖ ^ 2) - 1) • ν + e y := by
    rw [sub_smul, one_smul, capPoint]
    abel
  rw [hform]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hν, mul_one, e.norm_map, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

/-- The cap parametrization is smooth in the open unit ball. -/
public theorem contDiffOn_capPoint (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) :
    ContDiffOn ℝ ∞ (capPoint ν e) (ball 0 1) := by
  intro y hy
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hy
    have h := pow_lt_pow_left₀ hy (norm_nonneg y) two_ne_zero
    norm_num at h ⊢
    linarith
  have hsub : ContDiffAt ℝ ∞ (fun u : Point D => 1 - ‖u‖ ^ 2) y :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  exact ((hsub.sqrt hpos.ne').smul_const ν |>.add e.toContinuousLinearMap.contDiff.contDiffAt).contDiffWithinAt

end BoundaryLayers.Series
