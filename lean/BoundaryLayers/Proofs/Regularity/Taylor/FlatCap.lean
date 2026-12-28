/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Taylor.CutCap

/-! Flatness of an individual removed cap tip. -/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.Taylor

open KernelExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

public theorem removed_bound (hD : 0 < D)
    {ν n n₀ : Point (D + 1)} {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    {b : (ℝ × Point D) × Point (D + 1) → W} {β : ℕ → ℝ} (hb : Profile b β)
    (hν : ‖ν‖ = 1) (hn : ‖n‖ = 1) (he : ∀ x, ⟪ν, e x⟫ = 0)
    {δ : ℝ} (hδ : 0 < δ) (hnear : δ ≤ ‖n₀ - ν‖) (l : ℕ) (t : Point (D + 1)) :
    ‖tip e (δ / 8) n • term ν e b (n, t)‖ ≤
      β 0 * ((2 : ℝ) ^ (l + 1) * ‖n - n₀‖ ^ (l + 1)) * δ⁻¹ ^ l := by
  have hβ := hb.nonneg hD 0
  have hnonneg : 0 ≤ β 0 * ((2 : ℝ) ^ (l + 1) * ‖n - n₀‖ ^ (l + 1)) * δ⁻¹ ^ l := by positivity
  by_cases hp : 0 < ⟪ν, n⟫
  · by_cases hcut : 2 * (δ / 8) ≤ ‖tang e n‖
    · rwa [tip_zero (by positivity) hcut, zero_smul, norm_zero]
    have hd₁ := LocalForm.dist_le_project_radius hν hn he hp
    rw [← LocalForm.adjoint_norm_project hν he n] at hd₁
    change ‖n - ν‖ ≤ 2 * ‖tang e n‖ at hd₁
    have hd₂ : δ ≤ 2 * ‖n - n₀‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub n₀ n ν
      rw [norm_sub_rev n₀ n] at htri
      linarith [lt_of_not_ge hcut]
    have hδ' : 1 ≤ (2 * ‖n - n₀‖) * δ⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hδ, one_mul]
      exact hd₂
    rw [norm_smul, Real.norm_of_nonneg (tip_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (tip_le_one _ _ _)).trans ?_
    calc
      _ ≤ ‖tang e n‖ * β 0 :=
        (cap_size hD hb (n,t)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hβ)
      _ ≤ δ * β 0 := mul_le_mul_of_nonneg_right (by linarith [lt_of_not_ge hcut]) hβ
      _ ≤ δ * β 0 * ((2 * ‖n - n₀‖) * δ⁻¹) ^ (l + 1) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hδ')
      _ = _ := by
        rw [mul_pow, mul_pow, pow_succ' (δ⁻¹)]
        field_simp
  · rwa [term, capCone, ite_eq_right hp, smul_zero, norm_zero]

end BoundaryLayers.Taylor
