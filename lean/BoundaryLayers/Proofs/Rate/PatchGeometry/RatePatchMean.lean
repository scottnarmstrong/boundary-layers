/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.PatchErrors
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- Integrate the almost-everywhere Hölder modulus on the patch.
AKMP L1642–1659, SZ16 L3374–3396 and SZ17 L302–304. -/
public theorem RatePatchMean.proof : RatePatchMean.Stmt := by
  intro d Ω R α hd hR hα _
  obtain ⟨C, hC, hball⟩ := RatePatchGeometry.surface_ball_bound Ω hd
  have : IsFiniteMeasure (surface Ω) := RatePatchGeometry.surface_finite Ω hball
  refine ⟨C * R ^ (d - 1) * R ^ α, by positivity, ?_⟩
  intro p a B M c w V ha hB hM hw hws hwM hV hmod
  have hr := mul_pos hR ha
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hwBound : ∀ᵐ x ∂surface Ω, ‖w x‖ ≤ M :=
    hae.mono fun x hx => by simpa only [Real.norm_eq_abs] using hwM x hx
  have hwV : Integrable (w * V) (surface Ω) :=
    (hV.integrable le_top).bdd_mul hw.aestronglyMeasurable hwBound
  change Integrable (fun x => w x * V x) (surface Ω) at hwV
  have hwc : Integrable (fun x => w x * c) (surface Ω) :=
    (integrable_const c).bdd_mul hw.aestronglyMeasurable hwBound
  refine ⟨hwV, ?_⟩
  have hpoint : ∀ᵐ x ∂surface Ω, x ∈ Metric.ball p (R * a) →
      |w x * (c - V x)| ≤ M * (B * (R * a) ^ α) := by
    filter_upwards [hae, hmod] with x hx hmodx hb
    have hdα : dist x p ^ α ≤ (R * a) ^ α :=
      Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.mp hb).le hα.le
    rw [abs_mul, abs_sub_comm c]
    exact mul_le_mul (hwM x hx) ((hmodx hb).trans (mul_le_mul_of_nonneg_left hdα hB))
      (abs_nonneg _) hM
  have hest := RatePatchGeometry.surface_patch_integral_le hr hC.le
    (mul_nonneg hM (mul_nonneg hB (Real.rpow_nonneg hr.le _))) (hball p _ hr) hws hpoint
  simp only [mul_sub] at hest
  rw [integral_sub hwc hwV, integral_mul_const, mul_comm _ c] at hest
  calc
    _ ≤ M * (B * (R * a) ^ α) * (C * (R * a) ^ (d - 1)) := hest
    _ = (C * R ^ (d - 1) * R ^ α) * a ^ (d - 1) * M * B * a ^ α := by
      rw [Real.mul_rpow hR.le ha.le, mul_pow]
      ring

end BoundaryLayers
