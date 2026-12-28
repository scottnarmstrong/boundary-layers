/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.MeanValue

/-! Interpolation: polynomial bounds for all derivatives and a very small sup norm give small derivatives. One
derivative at a time, by a difference quotient in a small ball and a return along the segment. -/

open Set Metric
open scoped ContDiff

namespace BoundaryLayers

namespace Interpolation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative at the center of a ball, from the size of the function and the Lipschitz constant of the
derivative. -/
private theorem norm_fderiv_le_of_ball {g : E → F} {z : E} {r t η M : ℝ} (ht : 0 < t) (htr : t < r)
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hg : ∀ w ∈ ball z r, DifferentiableAt ℝ g w)
    (hsmall : ∀ w ∈ ball z r, ‖g w‖ ≤ η)
    (hlip : ∀ w ∈ ball z r, ‖fderiv ℝ g w - fderiv ℝ g z‖ ≤ M * ‖w - z‖) :
    ‖fderiv ℝ g z‖ ≤ 2 * η / t + M * t := by
  have hsub : closedBall z t ⊆ ball z r := closedBall_subset_ball htr
  have hz : z ∈ closedBall z t := mem_closedBall_self ht.le
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hw : z + t • v ∈ closedBall z t := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg ht.le]
  have hmv := (convex_closedBall z t).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := g)
    (φ := fderiv ℝ g z) (C := M * t) (fun w hw' => hg w (hsub hw'))
    (fun w hw' => (hlip w (hsub hw')).trans (by
      gcongr
      rwa [← dist_eq_norm, ← mem_closedBall])) hz hw
  rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one] at hmv
  have h1 : t * ‖fderiv ℝ g z v‖ ≤ 2 * η + M * t * t := by
    have h2 : ‖t • fderiv ℝ g z v‖ ≤ ‖g (z + t • v) - g z‖ +
        ‖g (z + t • v) - g z - t • fderiv ℝ g z v‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      rw [sub_sub_cancel]
    rw [norm_smul, Real.norm_of_nonneg ht.le] at h2
    have h3 : ‖g (z + t • v) - g z‖ ≤ η + η :=
      (norm_sub_le _ _).trans (add_le_add (hsmall _ (hsub hw)) (hsmall _ (hsub hz)))
    linarith
  have h4 : 2 * η / t + M * t = (2 * η + M * t * t) / t := by field_simp
  rw [h4, le_div_iff₀ ht, mul_comm]
  exact h1

/-- One derivative on a convex set of diameter at most `K` which contains a ball of radius `ρ`. The number `s` is
the factor by which this ball is shrunk towards the point. -/
private theorem norm_fderiv_le_of_convex {g : E → F} {S : Set E} {x y : E} {ρ s η M K : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s ≤ 1) (hη : 0 ≤ η) (hM : 0 ≤ M) (hS : Convex ℝ S)
    (hball : ball y ρ ⊆ S) (hbdd : Bornology.IsBounded S) (hdiam : diam S ≤ K)
    (hg : ∀ w ∈ S, DifferentiableAt ℝ g w) (hsmall : ∀ w ∈ S, ‖g w‖ ≤ η)
    (hlip : ∀ a ∈ S, ∀ b ∈ S, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ M * ‖a - b‖) (hx : x ∈ S) :
    ‖fderiv ℝ g x‖ ≤ 2 * η / (s * ρ / 2) + M * (s * ρ / 2) + M * (s * K) := by
  have hy : y ∈ S := hball (mem_ball_self hρ)
  set z := x + s • (y - x) with hz
  have hsub : ball z (s * ρ) ⊆ S := by
    intro w hw
    set y' := y + s⁻¹ • (w - z) with hy'
    have hy'S : y' ∈ S := by
      apply hball
      rw [mem_ball, dist_eq_norm, hy', add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs, ← dist_eq_norm]
      exact hw
    have hw' : w = x + s • (y' - x) := by
      have : y' - x = (y - x) + s⁻¹ • (w - z) := by
        rw [hy']
        abel
      rw [this, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hz]
      abel
    rw [hw']
    exact hS.add_smul_sub_mem hx hy'S ⟨hs.le, hs1⟩
  have hzS : z ∈ S := hsub (mem_ball_self (mul_pos hs hρ))
  have h1 : ‖fderiv ℝ g z‖ ≤ 2 * η / (s * ρ / 2) + M * (s * ρ / 2) :=
    norm_fderiv_le_of_ball (r := s * ρ) (by positivity) (half_lt_self (mul_pos hs hρ)) hη hM
      (fun w hw => hg w (hsub hw)) (fun w hw => hsmall w (hsub hw))
      (fun w hw => hlip w (hsub hw) z hzS)
  have h2 : ‖x - z‖ ≤ s * K := by
    have : x - z = s • (x - y) := by
      rw [hz, sub_add_cancel_left, ← smul_neg, neg_sub]
    rw [this, norm_smul, Real.norm_of_nonneg hs.le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ((dist_le_diam_of_mem hbdd hx hy).trans hdiam) hs.le
  have h3 : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ g z‖ + ‖fderiv ℝ g x - fderiv ℝ g z‖ :=
    norm_le_norm_add_norm_sub' _ _
  have h4 : ‖fderiv ℝ g x - fderiv ℝ g z‖ ≤ M * (s * K) :=
    (hlip x hx z hzS).trans (mul_le_mul_of_nonneg_left h2 hM)
  linarith

/-- The choice of the powers of `K`. -/
private theorem arith {K : ℝ} (hK : 2 ≤ K) (b m N : ℕ) :
    2 * (K ^ (b + m + 2 * N + 6))⁻¹ / ((K ^ (m + N + 3))⁻¹ * (K ^ b)⁻¹ / 2) +
      K ^ m * ((K ^ (m + N + 3))⁻¹ * (K ^ b)⁻¹ / 2) + K ^ m * ((K ^ (m + N + 3))⁻¹ * K) ≤
      (K ^ N)⁻¹ := by
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have h4 : (4 : ℝ) ≤ K ^ 2 := by nlinarith
  have hb1 : (K ^ b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK1)
  have hs0 : 0 < (K ^ (m + N + 3))⁻¹ := by positivity
  have hfirst : 2 * (K ^ (b + m + 2 * N + 6))⁻¹ / ((K ^ (m + N + 3))⁻¹ * (K ^ b)⁻¹ / 2) ≤
      (K ^ (N + 1))⁻¹ := by
    have e1 : 2 * (K ^ (b + m + 2 * N + 6))⁻¹ / ((K ^ (m + N + 3))⁻¹ * (K ^ b)⁻¹ / 2) =
        4 * ((K ^ (N + 1))⁻¹ * (K ^ 2)⁻¹) := by
      simp only [pow_add, two_mul N]
      field_simp
      ring
    rw [e1]
    calc 4 * ((K ^ (N + 1))⁻¹ * (K ^ 2)⁻¹) = (K ^ (N + 1))⁻¹ * (4 * (K ^ 2)⁻¹) := by ring
      _ ≤ (K ^ (N + 1))⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv]
        exact (div_le_one (by positivity)).2 h4
      _ = (K ^ (N + 1))⁻¹ := mul_one _
  have hrest : K ^ m * ((K ^ (m + N + 3))⁻¹ * (K ^ b)⁻¹ / 2) + K ^ m * ((K ^ (m + N + 3))⁻¹ * K) ≤
      (K ^ (N + 1))⁻¹ := by
    have h5 : (K ^ b)⁻¹ / 2 + K ≤ K * K := by nlinarith
    calc K ^ m * ((K ^ (m + N + 3))⁻¹ * (K ^ b)⁻¹ / 2) + K ^ m * ((K ^ (m + N + 3))⁻¹ * K)
        = K ^ m * (K ^ (m + N + 3))⁻¹ * ((K ^ b)⁻¹ / 2 + K) := by ring
      _ ≤ K ^ m * (K ^ (m + N + 3))⁻¹ * (K * K) := by gcongr
      _ = (K ^ (N + 1))⁻¹ := by
        simp only [pow_add]
        field_simp
  have hlast : (K ^ (N + 1))⁻¹ + (K ^ (N + 1))⁻¹ ≤ (K ^ N)⁻¹ := by
    have e2 : (K ^ (N + 1))⁻¹ + (K ^ (N + 1))⁻¹ = (K ^ N)⁻¹ * (2 / K) := by
      rw [pow_succ]
      field_simp
      ring
    rw [e2]
    calc (K ^ N)⁻¹ * (2 / K) ≤ (K ^ N)⁻¹ * 1 := by
          gcongr
          exact (div_le_one hK0).2 hK
      _ = (K ^ N)⁻¹ := mul_one _
  linarith

end Interpolation

open Interpolation in
/-- Interpolation between bounds for all derivatives and a small sup norm. -/
public theorem RegInterpolation.proof : RegInterpolation.Stmt := by
  intro e b D j
  induction j with
  | zero =>
    intro N
    refine ⟨N, ?_⟩
    intro E F _ _ _ _ _ _ K S y f _ _ _ _ _ _ _ hsmall x hx
    rw [norm_iteratedFDeriv_zero]
    exact hsmall x hx
  | succ j ih =>
    intro N
    obtain ⟨N', hN'⟩ := ih (b + e (j + 2) + 2 * N + 6)
    refine ⟨N', ?_⟩
    intro E F _ _ _ _ _ hD K S y f hK hSo hSc hball hbdd hdiam hf hsmall x hx
    have hK0 : (0 : ℝ) < K := by linarith
    have hK1 : (1 : ℝ) ≤ K := by linarith
    have hdiff : ∀ i : ℕ, ∀ w ∈ S, DifferentiableAt ℝ (iteratedFDeriv ℝ i f) w := fun i w hw =>
      (hf.1.contDiffAt (hSo.mem_nhds hw)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top i)
    have hlip : ∀ a ∈ S, ∀ c ∈ S,
        ‖fderiv ℝ (iteratedFDeriv ℝ j f) a - fderiv ℝ (iteratedFDeriv ℝ j f) c‖ ≤
          K ^ e (j + 2) * ‖a - c‖ := by
      intro a ha c hc
      have h1 : ‖iteratedFDeriv ℝ (j + 1) f a - iteratedFDeriv ℝ (j + 1) f c‖ ≤
          K ^ e (j + 2) * ‖a - c‖ :=
        hSc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (hdiff (j + 1))
          (fun w hw => by
            rw [norm_fderiv_iteratedFDeriv]
            exact hf.2 (j + 2) w hw) hc ha
      rw [fderiv_iteratedFDeriv]
      simp only [Function.comp_apply]
      rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      exact h1
    have hstep := norm_fderiv_le_of_convex (g := iteratedFDeriv ℝ j f) (S := S) (x := x) (y := y)
      (ρ := (K ^ b)⁻¹) (s := (K ^ (e (j + 2) + N + 3))⁻¹)
      (η := (K ^ (b + e (j + 2) + 2 * N + 6))⁻¹) (M := K ^ e (j + 2)) (K := K)
      (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hK1)) (by positivity)
      (by positivity) hSc hball hbdd hdiam (hdiff j)
      (hN' E F hD K S y f hK hSo hSc hball hbdd hdiam hf hsmall) hlip hx
    rw [norm_fderiv_iteratedFDeriv] at hstep
    exact hstep.trans (arith hK b (e (j + 2)) N)

end BoundaryLayers
