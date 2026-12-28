/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Ball

/-! Cap coordinates. -/

open scoped RealInnerProductSpace

namespace BoundaryLayers.Ball

variable {D : ℕ} {ν : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}

public theorem cap_zero : capPoint ν e 0 = ν := by
  simp [capPoint]

public theorem cap_inner (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) (y : Point D) :
    ⟪ν, capPoint ν e y⟫ = √(1 - ‖y‖ ^ 2) := by
  rw [capPoint, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν, he]
  ring

public theorem cap_norm (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0) {y : Point D}
    (hy : ‖y‖ ≤ 1) : ‖capPoint ν e y‖ = 1 := by
  have hs : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [capPoint, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    hν, mul_one, Real.sq_sqrt hs, real_inner_smul_left, he, e.norm_map]
  ring

public theorem cap_dist (hν : ‖ν‖ = 1) {y : Point D} (hy : ‖y‖ ≤ 1) :
    ‖capPoint ν e y - ν‖ ≤ 2 * ‖y‖ := by
  have hnon : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hsq := Real.sq_sqrt hnon
  have hs : √(1 - ‖y‖ ^ 2) ≤ 1 := by nlinarith [Real.sqrt_nonneg (1 - ‖y‖ ^ 2)]
  have hl : 1 - ‖y‖ ≤ √(1 - ‖y‖ ^ 2) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [hsq]
    nlinarith [mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hy)]
  have heq : capPoint ν e y - ν = (√(1 - ‖y‖ ^ 2) - 1) • ν + e y := by
    rw [capPoint, sub_smul, one_smul]
    abel
  calc
    _ ≤ ‖(√(1 - ‖y‖ ^ 2) - 1) • ν‖ + ‖e y‖ := heq ▸ norm_add_le _ _
    _ ≤ 2 * ‖y‖ := by
      rw [norm_smul, e.norm_map, hν, mul_one, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs)]
      linarith

/-- The tangential vector of a slow mode after dividing by the signed radius. -/
@[expose] public noncomputable def slowVector (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    (x : ℝ × Point D) : Point (D + 1) :=
  (x.1 * ‖x.2‖ ^ 2) • ν - √(1 - ‖x.1 • x.2‖ ^ 2) • e x.2

public theorem cap_project_slow (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0)
    (x : ℝ × Point D) (hx : ‖x.1 • x.2‖ ≤ 1) (α : ℝ) :
    project (capPoint ν e (x.1 • x.2)) (α • ν) = x.1 • (α • slowVector ν e x) := by
  have hs : 0 ≤ 1 - ‖x.1 • x.2‖ ^ 2 := by nlinarith [norm_nonneg (x.1 • x.2)]
  have hinner : ⟪capPoint ν e (x.1 • x.2), α • ν⟫ = α * √(1 - ‖x.1 • x.2‖ ^ 2) := by
    rw [real_inner_smul_right, real_inner_comm, cap_inner hν he]
  rw [project, hinner, slowVector, capPoint, map_smul, smul_add, smul_sub, smul_sub]
  simp only [smul_smul]
  rw [sub_add_eq_sub_sub, ← sub_smul]
  congr 2
  have ht : α - α * √(1 - ‖x.1 • x.2‖ ^ 2) * √(1 - ‖x.1 • x.2‖ ^ 2) =
      x.1 * (α * (x.1 * ‖x.2‖ ^ 2)) := by
    calc
      _ = α * (1 - √(1 - ‖x.1 • x.2‖ ^ 2) ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  all_goals first | exact ht | ring

public theorem slowVector_norm (hν : ‖ν‖ = 1) (he : ∀ y, ⟪ν, e y⟫ = 0)
    (x : ℝ × Point D) (hx : ‖x.1 • x.2‖ ≤ 1) :
    ‖slowVector ν e x‖ = ‖x.2‖ := by
  have hs : 0 ≤ 1 - ‖x.1 • x.2‖ ^ 2 := by nlinarith [norm_nonneg (x.1 • x.2)]
  have hs' : 0 ≤ 1 - x.1 ^ 2 * ‖x.2‖ ^ 2 := by
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using hs
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [slowVector, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, he]
  simp only [norm_smul, hν, e.norm_map, mul_one, mul_zero, sub_zero, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hs']
  ring

end BoundaryLayers.Ball
