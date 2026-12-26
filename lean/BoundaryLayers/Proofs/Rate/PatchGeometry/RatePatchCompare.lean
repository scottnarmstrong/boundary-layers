/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.PatchErrors
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- Surface growth on the reference domain, from the bound on the domain class. -/
public theorem RatePatchGeometry.surface_ball_bound (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ (p : Point d) (r : ℝ), 0 < r →
      surface Ω (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ (d - 1)) := by
  obtain ⟨C, hC, hball⟩ := DomainSurfaceBall.proof Ω hd
  have href : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  exact ⟨C, hC, hball Ω.interior Ω.normal href⟩

/-- The reference surface is finite by boundedness and surface growth. -/
public theorem RatePatchGeometry.surface_finite (Ω : Domain d)
    {C : ℝ} (hball : ∀ (p : Point d) (r : ℝ), 0 < r →
      surface Ω (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ (d - 1))) :
    IsFiniteMeasure (surface Ω) := by
  obtain ⟨r, hr, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 r :=
    hae.mono fun _ hx _ => hsub hx
  exact ⟨(measure_mono_ae hcover).trans_lt ((hball 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

/-- Restrict the integral of a weighted amplitude to its patch and apply the
surface area bound. AKMP L1439–1477 and L1642–1659. -/
public theorem RatePatchGeometry.surface_patch_integral_le {Ω : Domain d} {p : Point d}
    {r C D : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hball : surface Ω (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ (d - 1)))
    {w F : Point d → ℝ} (hws : tsupport w ⊆ Metric.ball p r)
    (hbound : ∀ᵐ x ∂surface Ω, x ∈ Metric.ball p r → |w x * F x| ≤ D) :
    |∫ x, w x * F x ∂surface Ω| ≤ D * (C * r ^ (d - 1)) := by
  have hzero (x : Point d) (hx : x ∉ Metric.ball p r) : w x * F x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hws hs)), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  have hm : (surface Ω).real (Metric.ball p r) ≤ C * r ^ (d - 1) := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ C * r ^ (d - 1) by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hball
  exact (norm_setIntegral_le_of_norm_le_const_ae'
    (hball.trans_lt ENNReal.ofReal_lt_top) (by simpa only [Real.norm_eq_abs] using hbound)).trans
      (mul_le_mul_of_nonneg_left hm hD)

private theorem integrable_on_surface {Ω : Domain d} [IsFiniteMeasure (surface Ω)]
    {f : Point d → ℝ} (hf : ContinuousOn f (boundary Ω)) : Integrable f (surface Ω) := by
  have hcompact : IsCompact (boundary Ω) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  obtain hi := hf.integrableOn_of_subset_isCompact (μ := surface Ω) hcompact
    isClosed_frontier.measurableSet Subset.rfl (measure_ne_top _ _)
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  change IntegrableOn f (boundary Ω) (surface Ω) at hi
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi

/-- Integrate the pointwise corrector comparison over its patch.
AKMP L1439–1477 and SZ16 L3226–3239. -/
public theorem RatePatchCompare.proof : RatePatchCompare.Stmt := by
  intro d Ω R hd hR
  obtain ⟨C, hC, hball⟩ := RatePatchGeometry.surface_ball_bound Ω hd
  have : IsFiniteMeasure (surface Ω) := RatePatchGeometry.surface_finite Ω hball
  refine ⟨C * R ^ (d - 1), by positivity, ?_⟩
  intro p ε a B M w U V hε hea hB hM hw hws hU hV hpoint
  have hεpos := hε.1
  have ha := hεpos.trans_le hea
  have hr := mul_pos hR ha
  have hu : Integrable (w * U) (surface Ω) := integrable_on_surface (hw.continuousOn.mul hU)
  have hv : Integrable (w * V) (surface Ω) := integrable_on_surface (hw.continuousOn.mul hV)
  refine ⟨hu, hv, ?_⟩
  let q := Real.sqrt ε * bdryLog ε + ratePatchWeight ε a
  have hq : 0 ≤ q := by
    have hlog : 0 ≤ bdryLog ε := by
      apply Real.log_nonneg
      have := inv_nonneg.mpr hεpos.le
      linarith
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlog)
      (le_min zero_le_one (by positivity))
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hpoint' : ∀ᵐ x ∂surface Ω, x ∈ Metric.ball p (R * a) →
      |w x * (U x - V x)| ≤ M * (B * q) := by
    filter_upwards [hae] with x hx hb
    obtain ⟨hweight, hdiff⟩ := hpoint x ⟨hx, hb⟩
    rw [abs_mul]
    exact mul_le_mul hweight hdiff (abs_nonneg _) hM
  have heq : (fun x => w x * (U x - V x)) = fun x => (w * U) x - (w * V) x := by
    funext x
    exact mul_sub ..
  have hint := RatePatchGeometry.surface_patch_integral_le hr hC.le
    (mul_nonneg hM (mul_nonneg hB hq)) (hball p _ hr) hws hpoint'
  rw [heq, integral_sub hu hv] at hint
  change _ ≤ C * R ^ (d - 1) * a ^ (d - 1) * M * B * q
  calc
    _ ≤ M * (B * q) * (C * (R * a) ^ (d - 1)) := hint
    _ = _ := by rw [mul_pow]; ring

end BoundaryLayers
