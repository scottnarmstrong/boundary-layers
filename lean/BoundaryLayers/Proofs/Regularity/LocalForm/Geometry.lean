/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.Thickening

/-! Geometry of the Gauss map in the local form of the cone series. -/

open Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.LocalForm

variable {D d : ℕ}

/-- The quadratic supporting-plane estimates give a lower bound for normal differences. -/
private theorem normal_dist_lower (Ω : Domain d) :
    ∃ c > 0, ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω,
      c * ‖x - y‖ ≤ ‖Ω.normal x - Ω.normal y‖ := by
  obtain ⟨c, hc, hs⟩ := Ω.uniformConvexity
  refine ⟨2 * c, by positivity, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · simp [hxy]
  have h₁ := hs x hx y (frontier_subset_closure hy)
  have h₂ := hs y hy x (frontier_subset_closure hx)
  rw [← neg_sub x y, norm_neg, inner_neg_right] at h₂
  have hub := real_inner_le_norm (Ω.normal x - Ω.normal y) (x - y)
  rw [inner_sub_left] at hub
  apply le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  nlinarith only [h₁, h₂, hub]

private theorem norm_derivative_le_of_local {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x v : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, c * ‖f y - f x‖ ≤ ‖g y - g x‖) :
    c * ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ g x v‖ := by
  let p : ℝ → E := fun t => x + t • v
  have hp : HasDerivAt p v 0 := by
    simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp0 : p 0 = x := by simp [p]
  have hpcont : Tendsto p (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    rw [← hp0]
    exact hp.continuousAt.continuousWithinAt
  have hf' := (hp0 ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x) (p 0)).comp_hasDerivAt 0 hp
  have hg' := (hp0 ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x) (p 0)).comp_hasDerivAt 0 hp
  apply le_of_tendsto_of_tendsto (hf'.tendsto_slope_zero.norm.const_mul c) hg'.tendsto_slope_zero.norm
  filter_upwards [hpcont.eventually h] with t ht
  simp only [zero_add, Function.comp_apply]
  change c * ‖t⁻¹ • (f (p t) - f (p 0))‖ ≤ ‖t⁻¹ • (g (p t) - g (p 0))‖
  rw [hp0, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

/-- In local coordinates the unit normal is a smooth injective immersion. -/
public theorem chartNormal_facts {Ω : Domain (D + 1)} {U : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (h : BoundaryChart Ω U ψ) :
    ContDiffOn ℝ ∞ (Ω.normal ∘ ψ) U ∧ InjOn (Ω.normal ∘ ψ) U ∧
      (∀ y ∈ U, ‖Ω.normal (ψ y)‖ = 1) ∧
      ∀ y ∈ U, Function.Injective (fderiv ℝ (Ω.normal ∘ ψ) y) := by
  obtain ⟨V, _, hV, hnormal⟩ := Ω.smoothNormal
  have hn : ContDiffOn ℝ ∞ (Ω.normal ∘ ψ) U :=
    hnormal.comp h.smooth fun _ hy => hV (h.mapsTo _ hy)
  obtain ⟨_, _, _, hunit⟩ := Ω.definingFunction
  obtain ⟨c, hc, hl⟩ := normal_dist_lower Ω
  refine ⟨hn, ?_, fun y hy => (hunit _ (h.mapsTo y hy)).2.1, ?_⟩
  · intro x hx y hy heq
    have hb := hl _ (h.mapsTo x hx) _ (h.mapsTo y hy)
    change Ω.normal (ψ x) = Ω.normal (ψ y) at heq
    rw [heq, sub_self, norm_zero] at hb
    exact h.injOn hx hy (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hb hc) (norm_nonneg _))))
  · intro x hx
    have hU := h.isOpen.mem_nhds hx
    have hψ := ((h.smooth x hx).contDiffAt hU).differentiableAt (by simp)
    have hn' := ((hn x hx).contDiffAt hU).differentiableAt (by simp)
    apply (fderiv ℝ (Ω.normal ∘ ψ) x).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hb := norm_derivative_le_of_local (v := v) hψ hn'
      (Filter.eventually_of_mem hU fun y hy => hl _ (h.mapsTo y hy) _ (h.mapsTo x hx))
    change fderiv ℝ (Ω.normal ∘ ψ) x v = 0 at hv
    rw [hv, norm_zero] at hb
    have hz := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hb hc) (norm_nonneg _))
    exact h.immersion x hx (by simpa using hz)

/-- A smooth immersed spherical chart maps every open subchart onto a relatively open set. -/
public theorem sphere_image_nhds {U : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ x ∈ U, ‖n x‖ = 1)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ n x)) {a : Point D} (ha : a ∈ U) :
    n '' U ∈ 𝓝[{z | ‖z‖ = 1}] n a := by
  let p : ℝ × Point D → Point (D + 1) := fun z => z.1 • n z.2
  let q : ℝ × Point D := (1, a)
  let T : (ℝ × Point D) →L[ℝ] Point (D + 1) :=
    (ContinuousLinearMap.fst ℝ ℝ (Point D)).smulRight (n a) +
      (fderiv ℝ n a).comp (ContinuousLinearMap.snd ℝ ℝ (Point D))
  have hU' := hU.mem_nhds ha
  have hna := (hn a ha).contDiffAt hU'
  have hn' := hna.differentiableAt (by simp)
  have hp : ContDiffAt ℝ ∞ p q := by
    exact contDiffAt_fst.smul (hna.comp q contDiffAt_snd)
  have hpd : HasFDerivAt p T q := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ (Point D)).hasFDerivAt (x := q)
    have hg := hn'.hasFDerivAt.comp q
      (ContinuousLinearMap.snd ℝ ℝ (Point D)).hasFDerivAt
    have he : ((Prod.fst : ℝ × Point D → ℝ) • (n ∘ Prod.snd)) = p := by funext z; simp [p]
    rw [← he]
    simpa [T, q, add_comm] using hf.smul hg
  have htangent (v : Point D) : inner ℝ (n a) (fderiv ℝ n a v) = 0 := by
    have hsq : (fun x => ‖n x‖ ^ 2) =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
      filter_upwards [hU'] with x hx
      simp [hu x hx]
    have hh := hn'.hasFDerivAt.norm_sq
    have he := (hh.congr_of_eventuallyEq hsq.symm).unique
      (hasFDerivAt_const (1 : ℝ) a)
    have hv := DFunLike.congr_fun he v
    simpa [innerSL_apply_apply] using hv
  have hTinj : Function.Injective T := by
    apply T.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    change z.1 • n a + fderiv ℝ n a z.2 = 0 at hz
    have h1 := congrArg (inner ℝ (n a)) hz
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu a ha,
      one_pow, mul_one, htangent, add_zero, inner_zero_right] at h1
    rw [h1, zero_smul, zero_add] at hz
    exact Prod.ext h1 (hi a ha (by simpa using hz))
  have hdim : Module.finrank ℝ (ℝ × Point D) = Module.finrank ℝ (Point (D + 1)) := by
    simp [Module.finrank_prod, Point, add_comm]
  have hsurj := (T.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hTinj
  have hmap := (hp.hasStrictFDerivAt' hpd (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hsurj)
  have hW : Ioi (0 : ℝ) ×ˢ U ∈ 𝓝 q :=
    (isOpen_Ioi.prod hU).mem_nhds ⟨zero_lt_one, ha⟩
  have hP : p '' (Ioi (0 : ℝ) ×ˢ U) ∈ 𝓝 (n a) := by
    have he : p q = n a := one_smul _ _
    rw [← he, ← hmap]
    exact Filter.mem_map.mpr (Filter.mem_of_superset hW fun _ hx => mem_image_of_mem p hx)
  refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hP) self_mem_nhdsWithin) ?_
  rintro z ⟨⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩, hz⟩
  change ‖t • n x‖ = 1 at hz
  have ht' : 0 < t := ht
  rw [norm_smul, hu x hx, mul_one, Real.norm_of_nonneg ht'.le] at hz
  exact ⟨x, hx, by simp [p, hz]⟩

/-- Poles sufficiently close to the normals over a compact set have centers in a compact subchart. -/
public theorem compact_centers {U S : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ x ∈ U, ‖n x‖ = 1)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ n x))
    (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ (K : Set (Point D)) (δ : ℝ), IsCompact K ∧ K ⊆ U ∧ 0 < δ ∧
      ∀ x ∈ S, ∀ ν : Point (D + 1), ‖ν‖ = 1 → ‖ν - n x‖ < δ → ν ∈ n '' K := by
  obtain ⟨ε, hε, hεU⟩ := hS.exists_cthickening_subset_open hU hSU
  let W := Metric.thickening ε S
  let K := Metric.cthickening ε S
  have hWK : W ⊆ K := Metric.thickening_subset_cthickening _ _
  have hWU : W ⊆ U := hWK.trans hεU
  let A := {z : Point (D + 1) | ‖z‖ = 1}
  let O := {z : A | (z : Point (D + 1)) ∈ n '' W}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨x, hx, hzx⟩
    have h := sphere_image_nhds Metric.isOpen_thickening (hn.mono hWU)
      (fun _ hy => hu _ (hWU hy)) (fun _ hy => hi _ (hWU hy)) hx
    have he : (z : Point (D + 1)) = n x := hzx.symm
    rw [← he] at h
    rw [nhdsWithin_eq_map_subtype_coe z.property, Filter.mem_map] at h
    exact h
  obtain ⟨O', hO', hpre⟩ := isOpen_induced_iff.mp hO
  have hSO : n '' S ⊆ O' := by
    rintro _ ⟨x, hx, rfl⟩
    let z : A := ⟨n x, hu x (hSU hx)⟩
    have hz : z ∈ O := ⟨x, Metric.self_subset_thickening hε S hx, rfl⟩
    change z ∈ Subtype.val ⁻¹' O'
    rwa [hpre]
  have hNS : IsCompact (n '' S) := hS.image_of_continuousOn (hn.continuousOn.mono hSU)
  obtain ⟨δ, hδ, hδO⟩ := hNS.exists_thickening_subset_open hO' hSO
  refine ⟨K, δ, hS.cthickening, hεU, hδ, fun x hx ν hν hνx => ?_⟩
  have ht : ν ∈ Metric.thickening δ (n '' S) :=
    Metric.mem_thickening_iff.mpr ⟨n x, mem_image_of_mem n hx, by simpa [dist_eq_norm] using hνx⟩
  let z : A := ⟨ν, hν⟩
  have hz : z ∈ Subtype.val ⁻¹' O' := hδO ht
  have hz' : z ∈ O := hpre ▸ hz
  exact image_mono hWK hz'

/-- A continuous positive function on a compact set has a positive lower bound. -/
public theorem compact_pos_bound {X : Type*} [TopologicalSpace X] {T : Set X} {f : X → ℝ}
    (hT : IsCompact T) (hf : ContinuousOn f T) (hp : ∀ z ∈ T, 0 < f z) :
    ∃ δ > 0, ∀ z ∈ T, δ ≤ f z := by
  rcases T.eq_empty_or_nonempty with he | hne
  · exact ⟨1, zero_lt_one, fun z hz => False.elim (by simp [he] at hz)⟩
  obtain ⟨z, hz, hzmin⟩ := hT.exists_isMinOn hne hf
  exact ⟨f z, hp z hz, fun _ hx => hzmin hx⟩

/-- Separation of distinct normal directions on compact parts of a chart. -/
public theorem compact_normal_separation {U K S : Set (Point D)} {n : Point D → Point (D + 1)}
    (hn : ContinuousOn n U) (hi : InjOn n U) (hK : IsCompact K) (hS : IsCompact S)
    (hKU : K ⊆ U) (hSU : S ⊆ U) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ a ∈ K, ∀ x ∈ S, r ≤ ‖x - a‖ → δ ≤ ‖n x - n a‖ := by
  let T := K ×ˢ S ∩ {z : Point D × Point D | r ≤ ‖z.2 - z.1‖}
  have hT : IsCompact T :=
    (hK.prod hS).inter_right (isClosed_le continuous_const (by fun_prop))
  let f : Point D × Point D → ℝ := fun z => ‖n z.2 - n z.1‖
  have hf : ContinuousOn f T :=
    ((hn.comp continuous_snd.continuousOn (fun _ hz => hSU hz.1.2)).sub
      (hn.comp continuous_fst.continuousOn (fun _ hz => hKU hz.1.1))).norm
  have hp : ∀ z ∈ T, 0 < f z := by
    intro z hz
    apply norm_pos_iff.mpr
    intro he
    have h := hi (hSU hz.1.2) (hKU hz.1.1) (sub_eq_zero.mp he)
    have hb := hz.2
    change r ≤ ‖z.2 - z.1‖ at hb
    rw [h, sub_self, norm_zero] at hb
    exact (not_le_of_gt hr) hb
  obtain ⟨δ, hδ, hb⟩ := compact_pos_bound hT hf hp
  exact ⟨δ, hδ, fun a ha x hx hax => hb (a, x) ⟨⟨ha, hx⟩, hax⟩⟩

/-- A compact family of zero-radius points has a common strip inside an open domain. -/
public theorem compact_radius_strip {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {W : Set (X × ℝ)} (hW : IsOpen W)
    (h0 : K ×ˢ ({0} : Set ℝ) ⊆ W) :
    ∃ r > 0, K ×ˢ Icc (-r) r ⊆ W := by
  obtain ⟨A, B, _, hB, hKA, h0B, hAB⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW h0
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h0B (mem_singleton 0)))
  refine ⟨ε / 2, by positivity, fun z hz => hAB ⟨hKA hz.1, hεB ?_⟩⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩

end BoundaryLayers.LocalForm
