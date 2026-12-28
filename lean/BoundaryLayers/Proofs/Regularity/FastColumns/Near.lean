/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform shrinking of continuation balls using the first derivative bound. -/

noncomputable section

open Set
open scoped ContDiff

namespace BoundaryLayers.FastColumns

public theorem ball_shrink {E : Type*} [PseudoMetricSpace E] {K : ℝ}
    (hK : 1 ≤ K) (x : E) {a b : ℕ} (hab : a ≤ b) :
    Metric.ball x (K ^ b)⁻¹ ⊆ Metric.ball x (K ^ a)⁻¹ :=
  Metric.ball_subset_ball (inv_anti₀ (pow_pos (zero_lt_one.trans_le hK) _) (pow_le_pow_right₀ hK hab))

public theorem near_center {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : ℝ} (hK : 1 ≤ K)
    {e : ℕ → ℕ} {b d : ℕ} {f : E → V} {z x : E}
    (hf : PowerBound (Metric.ball z (K ^ b)⁻¹) K e f)
    (hx : x ∈ Metric.ball z (K ^ (b + e 1 + d))⁻¹) :
    ‖f x - f z‖ ≤ (K ^ d)⁻¹ := by
  have hK₀ := zero_lt_one.trans_le hK
  have hx' := ball_shrink hK z (show b ≤ b + e 1 + d by omega) hx
  have hz := Metric.mem_ball_self (inv_pos.mpr (pow_pos hK₀ b)) (x := z)
  have hm := (convex_ball z ((K ^ b)⁻¹)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw => (hf.1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
    (fun w hw => by rw [← norm_iteratedFDeriv_one]; exact hf.2 1 w hw)
    hz hx'
  refine hm.trans ?_
  have ht := ball_shrink hK z (show e 1 + d ≤ b + e 1 + d by omega) hx
  have hd : ‖x - z‖ ≤ (K ^ (e 1 + d))⁻¹ := by
    exact (show ‖x - z‖ < _ by simpa only [Metric.mem_ball, dist_eq_norm] using ht).le
  calc
    _ ≤ K ^ e 1 * (K ^ (e 1 + d))⁻¹ := mul_le_mul_of_nonneg_left hd (pow_nonneg hK₀.le _)
    _ = _ := by rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK₀.ne'), one_mul]

end BoundaryLayers.FastColumns
