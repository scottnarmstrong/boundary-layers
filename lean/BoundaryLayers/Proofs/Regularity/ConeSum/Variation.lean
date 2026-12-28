/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.Geometry
import BoundaryLayers.Proofs.Regularity.Series.CapGeometry

/-! The linear term from the normal-dependent Neumann data. -/

noncomputable section

namespace BoundaryLayers.ConeSum

private theorem radial_error {D : ℕ} {ν ω : Point (D + 1)} (hν : ‖ν‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    ‖nearPoint ν ω r - ν - r • ω‖ ≤ r ^ 2 := by
  have hq : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs : √(1 - r ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hs' : 1 - r ^ 2 ≤ √(1 - r ^ 2) := by
    apply (Real.le_sqrt hq hq).mpr
    nlinarith [mul_nonneg hq (sq_nonneg r)]
  have hEq : nearPoint ν ω r - ν - r • ω = (√(1 - r ^ 2) - 1) • ν := by
    rw [nearPoint, sub_smul, one_smul]
    abel
  rw [hEq, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs)]
  linarith

/-- Varying both Neumann arrays adds a linear correction and a quadratic error. -/
public theorem normalVariation {D : ℕ} {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ν : Point (D + 1)} (hν : ‖ν‖ = 1)
    (e : Point D →ₗᵢ[ℝ] Point (D + 1))
    (Y : Point (D + 1) →L[ℝ] F) (U : Point (D + 1) → Point (D + 1) →L[ℝ] F)
    {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
       ‖U (capPoint ν e (r • θ)) - U ν‖ ≤ B * r) :
    ∃ (L : Point (D + 1) →L[ℝ] ℝ) (C : ℝ), ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      let n := capPoint ν e (r • θ)
      ‖(inner ℂ (Y n) (U n n)).re - (inner ℂ (Y ν) (U n ν)).re - r * L (e θ)‖ ≤ C * r ^ 2 := by
  let pair (x : F) : F →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  let L := (pair (Y ν)).comp (U ν) + (pair (U ν ν)).comp Y
  let C := 4 * ‖Y‖ * (‖U ν‖ + B) + 2 * (‖Y ν‖ + ‖Y‖) * B + ‖L‖
  refine ⟨L, C, fun θ r hθ hr hr' => ?_⟩
  let n := capPoint ν e (r • θ)
  let w := n - ν
  have hcoord : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
  have hw : ‖w‖ ≤ 2 * r := by
    have h := Series.dist_capPoint_le (e := e) hν (y := r • θ) (by rw [hcoord]; linarith)
    simpa only [w, n, hcoord] using h
  have hrad : ‖w - r • e θ‖ ≤ r ^ 2 := by
    have heq : n = nearPoint ν (e θ) r := by simp [n, capPoint, nearPoint, hcoord]
    rw [show w = n - ν from rfl, heq]
    exact radial_error hν hr.le hr'
  have hδ := hU θ r hθ hr hr'
  change ‖U n - U ν‖ ≤ B * r at hδ
  have hUn : ‖U n‖ ≤ ‖U ν‖ + B := by
    calc
      _ = ‖U n - U ν + U ν‖ := by rw [sub_add_cancel]
      _ ≤ ‖U n - U ν‖ + ‖U ν‖ := norm_add_le _ _
      _ ≤ B * r + ‖U ν‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hB (show 0 ≤ 1 - r by linarith)]
  have hYw : ‖Y w‖ ≤ ‖Y‖ * (2 * r) :=
    (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (ContinuousLinearMap.opNorm_nonneg _))
  have hUν : ‖(U n - U ν) ν‖ ≤ B * r := by
    simpa only [hν, mul_one] using ((U n - U ν).le_opNorm ν).trans
      (mul_le_mul_of_nonneg_right hδ (norm_nonneg ν))
  have hUw : ‖(U n - U ν) w‖ ≤ B * r * (2 * r) :=
    ((U n - U ν).le_opNorm w).trans
      (mul_le_mul hδ hw (norm_nonneg _) (by positivity))
  have hUnw : ‖U n w‖ ≤ (‖U ν‖ + B) * (2 * r) :=
    ((U n).le_opNorm w).trans
      (mul_le_mul hUn hw (norm_nonneg _) (add_nonneg (ContinuousLinearMap.opNorm_nonneg _) hB))
  have hSwap (z : F) :
      (inner ℂ (U ν ν) z).re = (inner ℂ z (U ν ν)).re := by
    have heq : star (inner ℂ z (U ν ν)) = inner ℂ (U ν ν) z := inner_conj_symm _ _
    simpa only [Complex.star_def, Complex.conj_re] using (congrArg Complex.re heq).symm
  have hlinear (z : Point (D + 1)) :
      L z = (inner ℂ (Y ν) (U ν z)).re + (inner ℂ (Y z) (U ν ν)).re := by
    change (inner ℂ (Y ν) (U ν z)).re + (inner ℂ (U ν ν) (Y z)).re = _
    rw [hSwap]
  let Q₁ := (inner ℂ (Y w) ((U n - U ν) ν)).re
  let Q₂ := (inner ℂ (Y ν) ((U n - U ν) w)).re
  let Q₃ := (inner ℂ (Y w) (U n w)).re
  let Q₄ := L (w - r • e θ)
  have hExp :
      (inner ℂ (Y n) (U n n)).re - (inner ℂ (Y ν) (U n ν)).re - r * L (e θ) =
        Q₁ + Q₂ + Q₃ + Q₄ := by
    have hn : n = ν + w := by dsimp [w]; abel
    simp only [Q₁, Q₂, Q₃, Q₄, map_sub, map_smul, smul_eq_mul, hlinear w,
      sub_apply, inner_sub_right, Complex.sub_re]
    conv_lhs =>
      congr
      · congr
        · rw [show Y n = Y ν + Y w by
                rw [← map_add, ← hn],
              show U n n = U n ν + U n w by
                rw [← map_add, ← hn]]
    simp only [inner_add_left, inner_add_right, Complex.add_re]
    ring
  change ‖(inner ℂ (Y n) (U n n)).re - (inner ℂ (Y ν) (U n ν)).re - r * L (e θ)‖ ≤ _
  rw [hExp]
  have hb (x y : F) : ‖(inner ℂ x y).re‖ ≤ ‖x‖ * ‖y‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hq₁ : ‖Q₁‖ ≤ ‖Y‖ * (2 * r) * (B * r) :=
    (hb _ _).trans (mul_le_mul hYw hUν (norm_nonneg _) (by positivity))
  have hq₂ : ‖Q₂‖ ≤ ‖Y ν‖ * (B * r * (2 * r)) :=
    (hb _ _).trans (mul_le_mul_of_nonneg_left hUw (norm_nonneg _))
  have hq₃ : ‖Q₃‖ ≤ ‖Y‖ * (2 * r) * ((‖U ν‖ + B) * (2 * r)) :=
    (hb _ _).trans (mul_le_mul hYw hUnw (norm_nonneg _) (by positivity))
  have hq₄ : ‖Q₄‖ ≤ ‖L‖ * r ^ 2 :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hrad (ContinuousLinearMap.opNorm_nonneg _))
  calc
    _ ≤ ‖Q₁‖ + ‖Q₂‖ + ‖Q₃‖ + ‖Q₄‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      unfold C
      linarith only [hq₁, hq₂, hq₃, hq₄]

end BoundaryLayers.ConeSum
