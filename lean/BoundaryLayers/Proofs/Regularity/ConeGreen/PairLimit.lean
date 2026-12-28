/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Absolute convergence of the depth pairings of a bounded potential and an integrable flux. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- A bounded measurable field can be paired with an integrable field over depth. -/
public theorem integrable_inner_of_bounded_left
    {u q : ℝ → U} {M : ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖u t‖ ≤ M) (hq : IntegrableOn q (Ioi 0)) :
    IntegrableOn (fun t => inner ℂ (u t) (q t)) (Ioi 0) := by
  refine (hq.norm.const_mul M).mono' ?_ ?_
  · exact (continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable (hu.prodMk hq.aestronglyMeasurable)
  · filter_upwards [hM] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Uniform convergence of one factor and convergence in absolute integral of the other factor
give convergence of the depth pairing. -/
public theorem tendsto_mixed_depth_pairing {u q : ℝ → U} {uR qR : ℕ → ℝ → U}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hUR : ∀ R, AEStronglyMeasurable (uR R) (volume.restrict (Ioi 0)))
    (hq : IntegrableOn q (Ioi 0)) (hQR : ∀ R, IntegrableOn (qR R) (Ioi 0))
    {M : ℝ} (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖u t‖ ≤ M)
    (hMR : ∀ R, ∀ᵐ t ∂volume.restrict (Ioi 0), ‖uR R t‖ ≤ M)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hE : ∀ᶠ R in atTop, ∀ᵐ t ∂volume.restrict (Ioi 0), ‖uR R t - u t‖ ≤ e R)
    (hL : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), inner ℂ (uR R t) (qR R t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), inner ℂ (u t) (q t))) := by
  have hi := integrable_inner_of_bounded_left hu hM hq
  have hiR (R : ℕ) := integrable_inner_of_bounded_left (hUR R) (hMR R) (hQR R)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun R => M * (∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖) +
      e R * (∫ t in Ioi (0 : ℝ), ‖q t‖)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hE] with R hErr
    rw [← integral_sub (hiR R) hi]
    have hd : IntegrableOn (fun t => ‖qR R t - q t‖) (Ioi 0) := ((hQR R).sub hq).norm
    have hInt := (hd.const_mul M).add (hq.norm.const_mul (e R))
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), ‖inner ℂ (uR R t) (qR R t) - inner ℂ (u t) (q t)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), M * ‖qR R t - q t‖ + e R * ‖q t‖ := by
        refine integral_mono_ae ((hiR R).sub hi).norm hInt ?_
        filter_upwards [hErr, hMR R] with t hU hUR'
        have heq : inner ℂ (uR R t) (qR R t) - inner ℂ (u t) (q t) =
            inner ℂ (uR R t) (qR R t - q t) + inner ℂ (uR R t - u t) (q t) := by
          rw [inner_sub_left, inner_sub_right]
          abel
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hUR' (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))))
      _ = _ := by
        rw [integral_add (hd.const_mul M) (hq.norm.const_mul (e R)),
          integral_const_mul, integral_const_mul]
  · simpa only [mul_zero, zero_mul, add_zero] using
      (hL.const_mul M).add (he.mul_const (∫ t in Ioi (0 : ℝ), ‖q t‖))

/-- An absolute depth-integral estimate controls each normalized mode potential reconstructed
from its boundary value and its depth derivative. -/
public theorem primitive_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} (hu : IntegrableOn u (Ioi 0)) (hv : IntegrableOn v (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(∫ s in 0..t, u s) - (∫ s in 0..t, v s)‖ ≤ ∫ s in Ioi (0 : ℝ), ‖u s - v s‖ := by
  simp only [intervalIntegral.integral_of_le ht]
  rw [← integral_sub (hu.mono_set Ioc_subset_Ioi_self) (hv.mono_set Ioc_subset_Ioi_self)]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set (hu.sub hv).norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ ht' => Ioc_subset_Ioi_self ht'))

end BoundaryLayers.ConeGreen
