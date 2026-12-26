/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Normals
public import BoundaryLayers.Statements.Found.Class
public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Surface density and Diophantine tails, following AKMP L495–527,
AKMP L633–637, SZ16 L2722–2746 and PROOF §6.4. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private theorem reference_in_class (Ω : Domain d) :
    InDomainClass Ω Ω.interior Ω.normal := by
  left
  exact ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

private theorem volume_le_surface_of_chart {D : Set (Point d)} {p ν : Point d}
    {ρ a r : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (area : GraphSurfaceArea.Stmt) (hd : 2 ≤ d) (hρ : 0 < ρ)
    (hg : BoundaryGraph D p ν ρ E h) (ha : a ≤ ρ)
    (hfit : ∀ z ∈ Metric.ball 0 a, p + E z - h z • ν ∈ Metric.ball p r) :
    volume (Metric.ball (0 : Point (d - 1)) a) ≤ domainSurface D (Metric.ball p r) := by
  let γ := fun z : Point (d - 1) => p + E z - h z • ν
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let μ : Measure (Point (d - 1)) := volume.restrict U
  let J := fun z => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
  have hγ : Measurable γ :=
    ((continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)).measurable
  have hdensity : μ ≤ μ.withDensity J := by
    calc
      μ = μ.withDensity 1 := withDensity_one.symm
      _ ≤ μ.withDensity J := withDensity_mono ?_
    exact ae_of_all _ fun z => by
      change 1 ≤ ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖fderiv ℝ h z‖]))
  have harea : Measure.map γ (μ.withDensity J) = (domainSurface D).restrict (γ '' U) :=
    area D p ν ρ E h hd hρ hg
  calc
    volume (Metric.ball (0 : Point (d - 1)) a) = μ (Metric.ball 0 a) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      exact congrArg volume (inter_eq_left.mpr (Metric.ball_subset_ball ha)).symm
    _ ≤ μ (γ ⁻¹' Metric.ball p r) := measure_mono hfit
    _ ≤ μ.withDensity J (γ ⁻¹' Metric.ball p r) := hdensity _
    _ = Measure.map γ (μ.withDensity J) (Metric.ball p r) :=
      (Measure.map_apply hγ Metric.isOpen_ball.measurableSet).symm
    _ ≤ domainSurface D (Metric.ball p r) := by
      rw [harea]
      exact Measure.restrict_le_self _

private theorem chart_dist_le {D : Set (Point d)} {p ν : Point d} {ρ L : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hρ : 0 < ρ) (hg : BoundaryGraph D p ν ρ E h)
    (hL : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ L)
    {z : Point (d - 1)} (hz : z ∈ Metric.ball 0 ρ) :
    dist (p + E z - h z • ν) p ≤ (1 + L) * ‖z‖ := by
  obtain ⟨hν, _, hsmooth, hzero, _, _, _⟩ := hg
  have hheight : ‖h z‖ ≤ L * ‖z‖ := by
    have hm := (convex_ball (0 : Point (d - 1)) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hsmooth.differentiable (by simp) x) hL (Metric.mem_ball_self hρ) hz
    simpa only [hzero, sub_zero] using hm
  calc
    dist (p + E z - h z • ν) p = ‖E z - h z • ν‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    _ ≤ ‖E z‖ + ‖h z • ν‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖h z‖ := by rw [E.norm_map, norm_smul, hν, mul_one]
    _ ≤ (1 + L) * ‖z‖ := by linarith

/-- AKMP L633–637 and SZ16 L2739–2746. Project a surface patch in the
ambient ball onto a tangential ball of comparable radius. -/
public theorem DioSurfaceBallLower.of_inputs
    (charts : DomainClassCharts.Stmt) (area : GraphSurfaceArea.Stmt) :
    DioSurfaceBallLower.Stmt (d := d) := by
  intro hd Ω
  obtain ⟨ρ, M, hρ, hρ₁, hM, hcharts⟩ := charts Ω hd
  let k := ρ / 2 / (1 + M 1)
  have hL : 0 < 1 + M 1 := by linarith [hM 1]
  have hk : 0 < k := by dsimp [k]; positivity
  have hkρ : k ≤ ρ := by
    exact (div_le_self (by positivity : 0 ≤ ρ / 2) (by linarith [hM 1])).trans (by linarith)
  let V := volume.real (Metric.ball (0 : Point (d - 1)) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Point (d - 1)) zero_lt_one).ne'
      measure_ball_lt_top.ne
  refine ⟨V * k ^ (d - 1), by positivity, ?_⟩
  intro p hp r hr
  obtain ⟨E, h, hg, hbound⟩ := hcharts _ _ (reference_in_class Ω) p hp
  let a := k * min r 1
  have ha : 0 < a := mul_pos hk (lt_min hr zero_lt_one)
  have haρ : a ≤ ρ := (mul_le_of_le_one_right hk.le (min_le_right _ _)).trans hkρ
  have hfit (z : Point (d - 1)) (hz : z ∈ Metric.ball 0 a) :
      p + E z - h z • Ω.normal p ∈ Metric.ball p r := by
    have hzρ := Metric.ball_subset_ball haρ hz
    have hz' := mem_ball_zero_iff.mp hz
    have hdist := chart_dist_le hρ hg
      (fun w hw => by simpa only [norm_iteratedFDeriv_one] using hbound 1 w hw) hzρ
    have hscale : (1 + M 1) * k = ρ / 2 := by
      dsimp [k]
      rw [mul_comm, div_mul_cancel₀ _ hL.ne']
    apply Metric.mem_ball.mpr
    calc
      dist (p + E z - h z • Ω.normal p) p ≤ (1 + M 1) * ‖z‖ := hdist
      _ < (1 + M 1) * a := mul_lt_mul_of_pos_left hz' hL
      _ = ρ / 2 * min r 1 := by rw [show a = k * min r 1 from rfl, ← mul_assoc, hscale]
      _ ≤ r := by
        calc
          ρ / 2 * min r 1 ≤ ρ / 2 * r :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ ≤ r := mul_le_of_le_one_left hr.le (by linarith)
  have hvol : volume (Metric.ball (0 : Point (d - 1)) a) =
      ENNReal.ofReal (V * k ^ (d - 1) * min r 1 ^ (d - 1)) := by
    rw [Measure.addHaar_ball_of_pos volume _ ha, finrank_euclideanSpace_fin]
    rw [show a = k * min r 1 from rfl, mul_pow, mul_assoc, ENNReal.ofReal_mul (le_of_lt hV)]
    dsimp [V]
    rw [ofReal_measureReal measure_ball_lt_top.ne, mul_comm]
  rw [← hvol]
  exact volume_le_surface_of_chart area hd hρ hg haρ hfit

private theorem normal_dist_ge {Ω : Domain d} {c : ℝ}
    (hsupport : ∀ x ∈ boundary Ω, ∀ y ∈ closure Ω.interior,
      c * ‖x - y‖ ^ 2 ≤ inner ℝ (Ω.normal x) (x - y))
    {x y : Point d} (hx : x ∈ boundary Ω) (hy : y ∈ boundary Ω) :
    2 * c * dist x y ≤ dist (Ω.normal x) (Ω.normal y) := by
  by_cases hxy : x = y
  · subst y
    simp
  rw [dist_eq_norm, dist_eq_norm]
  have h₁ := hsupport x hx y (frontier_subset_closure hy)
  have h₂ := hsupport y hy x (frontier_subset_closure hx)
  rw [← neg_sub x y, norm_neg, inner_neg_right] at h₂
  have hub := real_inner_le_norm (Ω.normal x - Ω.normal y) (x - y)
  rw [inner_sub_left] at hub
  apply le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  nlinarith only [h₁, h₂, hub]

private theorem ae_surface_boundary (Ω : Domain d) :
    ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem normal_cap_bound (ball : DomainSurfaceBall.Stmt)
    (hd : 2 ≤ d) (Ω : Domain d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v : Point d) (s : ℝ), 0 < s →
      surface Ω (Ω.normal ⁻¹' Metric.ball v s) ≤ ENNReal.ofReal (A * s ^ (d - 1)) := by
  obtain ⟨c, hc, hsupport⟩ := Ω.uniformConvexity
  obtain ⟨B, hB, hball⟩ := ball Ω hd
  refine ⟨B / c ^ (d - 1), by positivity, ?_⟩
  intro v s hs
  by_cases hcap : ∃ x ∈ boundary Ω, Ω.normal x ∈ Metric.ball v s
  · obtain ⟨x, hx, hxv⟩ := hcap
    have hsubset : Ω.normal ⁻¹' Metric.ball v s ≤ᵐ[surface Ω] Metric.ball x (s / c) := by
      filter_upwards [ae_surface_boundary Ω] with y hy
      intro hyv
      rw [mem_preimage, Metric.mem_ball] at hyv
      rw [Metric.mem_ball] at hxv ⊢
      have hlower := normal_dist_ge hsupport hy hx
      have hupper := dist_triangle (Ω.normal y) v (Ω.normal x)
      rw [dist_comm v (Ω.normal x)] at hupper
      apply (lt_div_iff₀ hc).mpr
      linarith only [hlower, hupper, hyv, hxv]
    calc
      surface Ω (Ω.normal ⁻¹' Metric.ball v s) ≤ surface Ω (Metric.ball x (s / c)) :=
        measure_mono_ae hsubset
      _ ≤ ENNReal.ofReal (B * (s / c) ^ (d - 1)) :=
        hball Ω.interior Ω.normal (reference_in_class Ω) x (s / c) (div_pos hs hc)
      _ = ENNReal.ofReal ((B / c ^ (d - 1)) * s ^ (d - 1)) := by
        rw [div_pow]
        congr 1
        ring
  · have hnull : Ω.normal ⁻¹' Metric.ball v s ≤ᵐ[surface Ω] (∅ : Set (Point d)) := by
      filter_upwards [ae_surface_boundary Ω] with x hx
      intro hxv
      exact False.elim (hcap ⟨x, hx, hxv⟩)
    exact (measure_mono_ae hnull).trans (by simp)

private theorem measurable_boundary_kappa (Ω : Domain d) (hk : Measurable (dioKappa (d := d))) :
    Measurable (boundaryKappa Ω) := by
  classical
  obtain ⟨U, _, hboundary, hn⟩ := Ω.smoothNormal
  have hb : MeasurableSet (boundary Ω) := isClosed_frontier.measurableSet
  let n := (boundary Ω).piecewise Ω.normal (fun _ => 0)
  have hn' : Measurable n :=
    (hn.continuousOn.mono hboundary).measurable_piecewise continuousOn_const hb
  have heq : boundaryKappa Ω = (boundary Ω).piecewise (dioKappa ∘ n) (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ boundary Ω <;> simp [boundaryKappa, n, hx]
  rw [heq]
  exact (hk.comp hn').piecewise hb measurable_const

private theorem ae_positive_of_tail {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) {C : ℝ} {b : ℕ} (hb : b ≠ 0)
    (htail : ∀ t : ℝ, 0 < t → μ {x | f x < t} ≤ ENNReal.ofReal (C * t ^ b)) :
    ∀ᵐ x ∂μ, 0 < f x := by
  have hcont : Continuous (fun t : ℝ => ENNReal.ofReal (C * t ^ b)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow b))
  have hcont₀ : ContinuousWithinAt (fun t : ℝ => ENNReal.ofReal (C * t ^ b)) (Ioi 0) 0 :=
    hcont.continuousWithinAt
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (C * t ^ b)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt, zero_pow hb] using hcont₀
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have hsub : {x | ¬ 0 < f x} ⊆ {x | f x < t} :=
    fun _ hx => (le_of_not_gt hx).trans_lt ht
  exact (measure_mono hsub).trans (htail t ht)

/-- AKMP L510–527 and SZ16 L2722–2737. The two quadratic support
inequalities control inverse normal caps, giving the boundary tail. -/
public theorem DioBoundaryTail.of_inputs (facts : DioKappaFacts.Stmt (d := d))
    (caps : DioTailFromCaps.Stmt (d := d)) (ball : DomainSurfaceBall.Stmt) :
    DioBoundaryTail.Stmt (d := d) := by
  intro hd Ω
  obtain ⟨hκ, _, hdio⟩ := facts
  obtain ⟨_, _, _, hdefining⟩ := Ω.definingFunction
  have hunit : ∀ᵐ x ∂surface Ω, ‖Ω.normal x‖ = 1 := by
    filter_upwards [ae_surface_boundary Ω] with x hx
    exact (hdefining x hx).2.1
  obtain ⟨A, hA, hcaps⟩ := normal_cap_bound ball hd Ω
  obtain ⟨C, hC, harithmetic⟩ := caps hd
  have htail (t : ℝ) (ht : 0 < t) :
      surface Ω {x | boundaryKappa Ω x < t} ≤ ENNReal.ofReal (C * A * t ^ (d - 1)) := by
    have heq : {x | boundaryKappa Ω x < t} =ᵐ[surface Ω]
        {x | dioKappa (Ω.normal x) < t} := by
      filter_upwards [ae_surface_boundary Ω] with x hx
      rw [boundaryKappa, ite_eq_left hx]
    rw [measure_congr heq]
    exact harithmetic (surface Ω) Ω.normal A hA hunit (fun v _ => hcaps v) t ht
  refine ⟨measurable_boundary_kappa Ω hκ, ?_, C * A, mul_pos hC hA, htail⟩
  have hpos := ae_positive_of_tail (surface Ω) (boundaryKappa Ω) (by omega) htail
  filter_upwards [hpos, hunit, ae_surface_boundary Ω] with x hx hnx hboundary
  refine ⟨hx, (hdio (Ω.normal x) hnx).1.mp ?_⟩
  simpa only [boundaryKappa, ite_eq_left hboundary] using hx

private theorem normal_of_unit_ball (Ω : Domain d) (hΩ : Ω.interior = Metric.ball 0 1)
    {x : Point d} (hx : x ∈ boundary Ω) : Ω.normal x = x := by
  change x ∈ frontier Ω.interior at hx
  have hxnorm : ‖x‖ = 1 := by
    have hx' : x ∈ frontier (Metric.ball (0 : Point d) 1) := hΩ ▸ hx
    simpa only [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hx'
  obtain ⟨_, _, _, hdefining⟩ := Ω.definingFunction
  have hn : ‖Ω.normal x‖ = 1 := (hdefining x hx).2.1
  have hy : Ω.normal x ∈ closure Ω.interior := by
    rw [hΩ, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hn]
  obtain ⟨c, hc, hsupport⟩ := Ω.uniformConvexity
  have hi : 0 ≤ inner ℝ (Ω.normal x) (x - Ω.normal x) :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hsupport x hx (Ω.normal x) hy)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hn] at hi
  have hsquare : ‖Ω.normal x - x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hn, hxnorm]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (Ω.normal x - x)]))

/-- AKMP L495–512. Apply the boundary estimate to the reference unit ball,
whose outward normal agrees with its boundary point. -/
public theorem DioSphereTail.of_inputs (facts : DioKappaFacts.Stmt (d := d))
    (caps : DioTailFromCaps.Stmt (d := d)) (ball : DomainSurfaceBall.Stmt)
    (unitBall : UnitBallDomain.Stmt) : DioSphereTail.Stmt (d := d) := by
  intro hd
  obtain ⟨Ω, hΩ⟩ := unitBall d hd
  have hμ : surface Ω = (Measure.euclideanHausdorffMeasure (d - 1)).restrict
      (Metric.sphere (0 : Point d) 1) := by
    rw [surface, boundary, hΩ, frontier_ball _ one_ne_zero]
  have heq : boundaryKappa Ω =ᵐ[surface Ω] dioKappa := by
    filter_upwards [ae_surface_boundary Ω] with x hx
    rw [boundaryKappa, ite_eq_left hx, normal_of_unit_ball Ω hΩ hx]
  obtain ⟨_, hpos, C, hC, htail⟩ := DioBoundaryTail.of_inputs facts caps ball hd Ω
  dsimp only
  rw [← hμ]
  refine ⟨?_, C, hC, ?_⟩
  · filter_upwards [hpos, heq] with x hx hxe
    simpa only [hxe] using hx.1
  · intro t ht
    have hsublevel : {x | boundaryKappa Ω x < t} =ᵐ[surface Ω] {x | dioKappa x < t} := by
      filter_upwards [heq] with x hxe
      simp only [hxe]
    rw [← measure_congr hsublevel]
    exact htail t ht

end BoundaryLayers
