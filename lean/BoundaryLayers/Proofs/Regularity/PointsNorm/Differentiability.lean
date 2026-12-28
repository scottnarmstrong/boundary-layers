/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Differentiability from the first polar coefficient. -/

open Set Filter
open scoped Topology

namespace BoundaryLayers.PointsNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniform quadratic polar remainder characterizes differentiability. -/
public theorem differentiable_iff_polar {f b : E → F} {δ M : ℝ} (hδ : 0 < δ)
    (h : ∀ w, ‖w‖ = 1 → ∀ r, 0 < r → r < δ →
      ‖f (r • w) - f 0 - r • b w‖ ≤ M * r ^ 2) :
    DifferentiableAt ℝ f 0 ↔ ∃ L : E →L[ℝ] F, ∀ w, ‖w‖ = 1 → b w = L w := by
  constructor
  · intro hf
    refine ⟨fderiv ℝ f 0, fun w hw => ?_⟩
    let p := fun t : ℝ => t • w
    have hp : HasDerivAt p w 0 := by
      simpa [p] using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hf' : HasFDerivAt f (fderiv ℝ f 0) (p 0) := by simpa [p] using hf.hasFDerivAt
    have hs := (hf'.comp_hasDerivAt 0 hp).tendsto_slope_zero_right
    have hs' : Tendsto (fun t : ℝ => t⁻¹ • (f (t • w) - f 0)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ f 0 w)) := by
      simpa [p, Function.comp_def, slope_def_field] using hs
    have hb : Tendsto (fun t : ℝ => t⁻¹ • (f (t • w) - f 0)) (𝓝[>] (0 : ℝ)) (𝓝 (b w)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hm : Tendsto (fun t : ℝ => M * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).const_mul M).continuousWithinAt.tendsto
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht htd
      have ht' : 0 < t := ht
      have hdiff : t⁻¹ • (f (t • w) - f 0) - b w =
          t⁻¹ • (f (t • w) - f 0 - t • b w) := by
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
      calc
        _ ≤ t⁻¹ * (M * t ^ 2) := mul_le_mul_of_nonneg_left (h w hw t ht' htd) (by positivity)
        _ = M * t := by field_simp
    exact tendsto_nhds_unique hb hs'
  · rintro ⟨L, hL⟩
    refine ⟨L, hasFDerivAt_iff_tendsto.mpr ?_⟩
    simp only [sub_zero]
    have hlim : Tendsto (fun z : E => M * ‖z‖) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_norm.continuousAt (x := (0 : E))).const_mul M).tendsto
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with z hz
    have hzδ : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    by_cases hz0 : z = 0
    · simp [hz0]
    let w := ‖z‖⁻¹ • z
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hw : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hzw : ‖z‖ • w = z := by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hr := h w hw ‖z‖ hpos hzδ
    rw [hzw, hL w hw, ← L.map_smul, hzw] at hr
    calc
      _ ≤ ‖z‖⁻¹ * (M * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = M * ‖z‖ := by field_simp

end BoundaryLayers.PointsNorm
