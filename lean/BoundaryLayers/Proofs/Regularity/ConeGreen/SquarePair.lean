/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.ModeSum
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Depth pairing of two square-integrable modes. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

local notation "depth" => (volume.restrict (Ioi (0 : ℝ)))

/-- The square-integrable part of a depth pairing can be estimated independently of the bounded part. -/
public theorem square_inner_integral_bound {u q : ℝ → U} (hu : MemLp u 2 depth) (hq : MemLp q 2 depth) :
    IntegrableOn (fun t => inner ℂ (u t) (q t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ‖inner ℂ (u t) (q t)‖) ≤
        Real.sqrt (∫ t in Ioi (0 : ℝ), ‖u t‖ ^ 2) *
        Real.sqrt (∫ t in Ioi (0 : ℝ), ‖q t‖ ^ 2) := by
  have hm : Integrable (fun t => ‖u t‖ * ‖q t‖) depth := hu.norm.integrable_mul hq.norm
  have hi : Integrable (fun t => inner ℂ (u t) (q t)) depth :=
    hm.mono' ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hq.aestronglyMeasurable))
      (ae_of_all _ fun t => norm_inner_le_norm _ _)
  refine ⟨hi, (integral_mono hi.norm hm (fun t => norm_inner_le_norm _ _)).trans ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioi (0 : ℝ))) Real.HolderConjugate.two_two
    (ae_of_all _ fun t => norm_nonneg (u t)) (ae_of_all _ fun t => norm_nonneg (q t)) (by simpa using hu.norm) (by simpa using hq.norm)
  simpa [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_of_nonneg (norm_nonneg _)] using hh

/-- Convergence in square depth integral is compatible with the mixed pairing. -/
public theorem tendsto_square_depth_pairing {u q : ℝ → U} {uR qR : ℕ → ℝ → U}
    (hu : MemLp u 2 depth) (hq : MemLp q 2 depth)
    (huR : ∀ R, MemLp (uR R) 2 depth) (hqR : ∀ R, MemLp (qR R) 2 depth)
    {B : ℝ} (hB : ∀ R, Real.sqrt (∫ t in Ioi (0 : ℝ), ‖qR R t‖ ^ 2) ≤ B)
    (hU : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖uR R t - u t‖ ^ 2) atTop (𝓝 0))
    (hQ : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), inner ℂ (uR R t) (qR R t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), inner ℂ (u t) (q t))) := by
  let M := Real.sqrt (∫ t in Ioi (0 : ℝ), ‖u t‖ ^ 2)
  let eu := fun R => Real.sqrt (∫ t in Ioi (0 : ℝ), ‖uR R t - u t‖ ^ 2)
  let eq := fun R => Real.sqrt (∫ t in Ioi (0 : ℝ), ‖qR R t - q t‖ ^ 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun R => eu R * B + M * eq R)
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun R => ?_) ?_
  · have h₁ := square_inner_integral_bound ((huR R).sub hu) (hqR R)
    have h₂ := square_inner_integral_bound hu ((hqR R).sub hq)
    simp only [Pi.sub_apply] at h₁ h₂
    have hi := (square_inner_integral_bound (huR R) (hqR R)).1
    have hj := (square_inner_integral_bound hu hq).1
    rw [← integral_sub hi hj]
    have hsplit (t : ℝ) :
        inner ℂ (uR R t) (qR R t) - inner ℂ (u t) (q t) =
          inner ℂ (uR R t - u t) (qR R t) + inner ℂ (u t) (qR R t - q t) := by
      rw [inner_sub_left, inner_sub_right]
      abel
    simp only [hsplit]
    rw [integral_add h₁.1 h₂.1]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_integral_le_integral_norm _).trans (h₁.2.trans (mul_le_mul_of_nonneg_left (hB R) (Real.sqrt_nonneg _))))
      ((norm_integral_le_integral_norm _).trans h₂.2))
  · have hu' : Tendsto eu atTop (𝓝 0) := by
      simpa only [eu, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto _).comp hU
    have hq' : Tendsto eq atTop (𝓝 0) := by
      simpa only [eq, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto _).comp hQ
    simpa only [zero_mul, mul_zero, add_zero] using (hu'.mul_const B).add (hq'.const_mul M)

end BoundaryLayers.ConeGreen
