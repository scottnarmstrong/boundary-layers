/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Sphere
public import BoundaryLayers.Proofs.Regularity.Interpolation.Derivatives

/-! Convex neighborhoods for polar interpolation for the series of cones. -/

open Set Metric
open scoped RealInnerProductSpace

namespace BoundaryLayers.Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polar points have open convex neighborhoods containing balls of uniform radius. -/
public theorem polar_convex_neighborhood {R ρ : ℝ} (hρ : 0 < ρ) (hρR : 4 * ρ ≤ R)
    (hR : R ≤ 1) (hρ₁ : 16 * ρ ≤ 1) {z : ℝ × E}
    (hz : z ∈ Ioo 0 R ×ˢ {θ : E | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}) :
    ∃ (U : Set (ℝ × E)) (y : ℝ × E), z ∈ U ∧ IsOpen U ∧ Convex ℝ U ∧
      ball y ρ ⊆ U ∧ Bornology.IsBounded U ∧ diam U ≤ 2 ∧
      U ⊆ Ioo 0 R ×ˢ {θ : E | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2} := by
  rcases hz with ⟨hr, hlo, hhi⟩
  let u := ‖z.2‖⁻¹ • z.2
  have hn : 0 < ‖z.2‖ := by linarith
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hz' : z.2 = ‖z.2‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hi : ⟪u, z.2⟫ = ‖z.2‖ := by
    conv_lhs => rw [hz']
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  let H : Set E := (innerSL ℝ u) ⁻¹' Ioi (1 / 2)
  let A := ball z.2 (8 * ρ) ∩ ball (0 : E) 2 ∩ H
  let v := (1 - 4 * ρ) • z.2 + (4 * ρ) • u
  let U := Ioo 0 R ×ˢ A
  have hfrac : 0 ≤ 1 - 4 * ρ := by linarith
  have hv₁ : ‖v‖ ≤ 2 - 4 * ρ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hfrac,
      Real.norm_of_nonneg (by positivity : 0 ≤ 4 * ρ), hu, mul_one]
    nlinarith [mul_nonneg hfrac (sub_nonneg.mpr hhi.le)]
  have hv₂ : 1 / 2 + 2 * ρ ≤ ⟪u, v⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hi,
      real_inner_self_eq_norm_sq, hu]
    norm_num
    nlinarith [mul_nonneg hfrac (sub_nonneg.mpr hlo.le)]
  have hv₃ : ‖v - z.2‖ ≤ 4 * ρ := by
    have hv : v - z.2 = (4 * ρ * (1 - ‖z.2‖)) • u := by
      dsimp only [v]
      calc
        (1 - 4 * ρ) • z.2 + (4 * ρ) • u - z.2 =
            (1 - 4 * ρ) • (‖z.2‖ • u) + (4 * ρ) • u - ‖z.2‖ • u := by
          exact congrArg (fun w : E => (1 - 4 * ρ) • w + (4 * ρ) • u - w) hz'
        _ = _ := by
          rw [smul_smul, ← add_smul, ← sub_smul]
          congr 1
          ring
    rw [hv, norm_smul, hu, mul_one, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * ρ)]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hH : IsOpen H := isOpen_Ioi.preimage (innerSL ℝ u).continuous
  have hcH : Convex ℝ H := (convex_Ioi _).linear_preimage (innerSL ℝ u).toLinearMap
  have hA : IsOpen A := (isOpen_ball.inter isOpen_ball).inter hH
  have hcA : Convex ℝ A := ((convex_ball _ _).inter (convex_ball _ _)).inter hcH
  have hAsub : A ⊆ {θ : E | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2} := by
    intro w hw
    have hwH : 1 / 2 < ⟪u, w⟫ := hw.2
    have hb := real_inner_le_norm u w
    rw [hu, one_mul] at hb
    exact ⟨hwH.trans_le hb, mem_ball_zero_iff.mp hw.1.2⟩
  have hballA : ball v ρ ⊆ A := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hsum : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := norm_le_norm_sub_add _ _
    have htri : ‖w - z.2‖ ≤ ‖w - v‖ + ‖v - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hinner := real_inner_le_norm u (v - w)
    rw [inner_sub_right, hu, one_mul, norm_sub_rev] at hinner
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      linarith
    · rw [mem_ball_zero_iff]
      linarith
    · change 1 / 2 < ⟪u, w⟫
      linarith
  have hballr : ball (R / 2) ρ ⊆ Ioo 0 R := by
    intro t ht
    have hh := abs_lt.mp (by simpa [mem_ball, Real.dist_eq] using ht : |t - R / 2| < ρ)
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hlarge : U ⊆ ball (R / 2, z.2) 1 := by
    rw [← ball_prod_same]
    intro w hw
    refine ⟨?_, ball_subset_ball (by linarith) hw.2.1.1⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  refine ⟨U, (R / 2, v), ⟨hr, ⟨mem_ball_self (by positivity), mem_ball_zero_iff.mpr hhi⟩, ?_⟩,
    isOpen_Ioo.prod hA, (convex_Ioo _ _).prod hcA, ?_, isBounded_ball.subset hlarge,
    (diam_mono hlarge isBounded_ball).trans (by simpa using diam_ball (x := (R / 2, z.2)) zero_le_one),
    fun w hw => ⟨hw.1, hAsub hw.2⟩⟩
  · change 1 / 2 < ⟪u, z.2⟫
    rwa [hi]
  · rw [← ball_prod_same]
    exact fun w hw => ⟨hballr hw.1, hballA hw.2⟩

end BoundaryLayers.Series
