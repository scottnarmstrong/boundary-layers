/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Class
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

/-! The fixed-scale class of PROOF §1. The support convention is the inward
half-space of SZ16 L773–778. The reference domain is as in AKMP L173–176. -/

private theorem domain_open {d : ℕ} (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨f, hf, hset, _⟩ := Ω.definingFunction
  rw [hset]
  exact isOpen_lt hf.continuous continuous_const

private theorem reference_support {d : ℕ} (Ω : Domain d) {p : Point d}
    (hp : p ∈ frontier Ω.interior) :
    ‖Ω.normal p‖ = 1 ∧ Ω.interior ⊆ halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)) := by
  obtain ⟨f, _, _, hf⟩ := Ω.definingFunction
  refine ⟨(hf p hp).2.1, ?_⟩
  obtain ⟨c, hc, hconv⟩ := Ω.uniformConvexity
  intro x hx
  have hxp : x ≠ p := by
    rintro rfl
    exact hp.2 (by rwa [(domain_open Ω).interior_eq])
  have hpos : 0 < c * ‖p - x‖ ^ 2 :=
    mul_pos hc (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp.symm)) _)
  have h := hpos.trans_le (hconv p hp x (subset_closure hx))
  rw [inner_sub_right] at h
  rw [real_inner_comm p (Ω.normal p), real_inner_comm x (Ω.normal p)] at h
  exact sub_pos.mp h

private def affineDilation {d : ℕ} (s : ℝ) (z : Point d) (hs : s ≠ 0) :
    Point d ≃ₜ Point d where
  toFun x := s • x + z
  invFun x := s⁻¹ • (x - z)
  left_inv x := by simp [smul_smul, hs]
  right_inv x := by simp [smul_smul, hs]
  continuous_toFun := (continuous_const_smul s).add continuous_const
  continuous_invFun := (continuous_id.sub continuous_const).const_smul s⁻¹

private theorem affineDilation_comp {d : ℕ} (s a : ℝ) (z b x : Point d) :
    s • (a • x + b) + z = (s * a) • x + (s • b + z) := by
  rw [smul_add, smul_smul, add_assoc]

private theorem inner_affineDilation {d : ℕ} (s : ℝ) (z x ν : Point d) :
    inner ℝ (s • x + z) ν = s * inner ℝ x ν + inner ℝ z ν := by
  simp [inner_add_left, real_inner_smul_left]

private theorem affine_halfSpace {d : ℕ} {s : ℝ} (hs : 0 < s) (z ν : Point d) (a : ℝ) :
    (fun x => s • x + z) '' halfSpace ν a = halfSpace ν (s * a + inner ℝ z ν) := by
  let e := affineDilation s z hs.ne'
  have ht (x : Point d) : e x ∈ halfSpace ν (s * a + inner ℝ z ν) ↔ x ∈ halfSpace ν a := by
    change inner ℝ (s • x + z) ν < _ ↔ inner ℝ x ν < a
    rw [inner_affineDilation, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hs]
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change (e x ∈ Set.image (⇑e) (halfSpace ν a)) ↔ _
  exact (e.injective.mem_set_image (s := halfSpace ν a)).trans (ht x).symm

private theorem halfSpace_level {d : ℕ} {ν : Point d} {a : ℝ} {p : Point d}
    (hp : p ∈ frontier (halfSpace ν a)) : inner ℝ p ν = a :=
  frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hp

/-- The geometry of the fixed-scale class in PROOF §§1.1 and 2.1–2.3. -/
public theorem DomainClassBasic.proof : DomainClassBasic.Stmt := by
  intro d Ω D n _ hD
  have transport (s : ℝ) (z : Point d) (hs : 1 ≤ s) :
      ∀ p ∈ frontier ((fun x => s • x + z) '' D), s⁻¹ • (p - z) ∈ frontier D := by
    let e := affineDilation s z (by linarith)
    intro p hp
    have hp' : p ∈ e '' frontier D := by rwa [e.image_frontier]
    obtain ⟨x, hx, rfl⟩ := hp'
    change e.symm (e x) ∈ frontier D
    simpa only [e.symm_apply_apply] using hx
  suffices h : IsOpen D ∧ D.Nonempty ∧ Convex ℝ D ∧
      (∀ p ∈ frontier D, ‖n p‖ = 1 ∧ D ⊆ halfSpace (n p) (inner ℝ p (n p))) ∧
      (∀ (s : ℝ) (z : Point d), 1 ≤ s →
        InDomainClass Ω ((fun x => s • x + z) '' D) (fun x => n (s⁻¹ • (x - z)))) by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
    exact fun hne => nonempty_frontier_iff.mpr ⟨h.2.1, hne⟩
  rcases hD with ⟨a, ha, b, rfl, hn⟩ | ⟨ν, hν, c, rfl, hn⟩ | rfl
  · have ha0 : 0 < a := by linarith
    let e := affineDilation a b ha0.ne'
    refine ⟨e.isOpenMap _ (domain_open Ω), Ω.nonempty.image _, ?_, ?_, ?_⟩
    · change Convex ℝ ((fun x => a • x + b) '' Ω.interior)
      have hc := (Ω.convex.smul a).translate b
      rw [← Set.image_smul, image_image] at hc
      simpa only [add_comm b] using hc
    · intro p hp
      have hp' : p ∈ e '' frontier Ω.interior := by rwa [e.image_frontier]
      obtain ⟨q, hq, rfl⟩ := hp'
      have hnorm : n (e q) = Ω.normal q := by
        have hqnorm := hn hp
        change n (e q) = Ω.normal (e.symm (e q)) at hqnorm
        simpa only [e.symm_apply_apply] using hqnorm
      rw [hnorm]
      obtain ⟨hu, hsupport⟩ := reference_support Ω hq
      refine ⟨hu, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      change inner ℝ (a • x + b) (Ω.normal q) < inner ℝ (a • q + b) (Ω.normal q)
      simp only [inner_affineDilation, add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha0]
      exact hsupport hx
    · intro s z hs
      have hs0 : s ≠ 0 := by linarith
      have hsa : 1 ≤ s * a := by nlinarith
      refine Or.inl ⟨s * a, hsa, s • b + z, ?_, ?_⟩
      · rw [dilatedDomain, dilatedDomain, image_image]
        exact image_congr (fun x _ => affineDilation_comp s a z b x)
      · intro p hp
        change n (s⁻¹ • (p - z)) = _
        rw [hn (transport s z hs p hp)]
        apply congrArg Ω.normal
        calc
          a⁻¹ • (s⁻¹ • (p - z) - b) =
              a⁻¹ • (s⁻¹ • ((p - z) - s • b)) := by
            congr 1
            rw [smul_sub s⁻¹ (p - z), smul_smul, inv_mul_cancel₀ hs0, one_smul]
          _ = (s * a)⁻¹ • (p - (s • b + z)) := by
            rw [smul_smul, mul_inv_rev, sub_sub, add_comm z]
  · have hsquare : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    refine ⟨isOpen_lt (continuous_id.inner continuous_const) continuous_const, ?_, ?_, ?_, ?_⟩
    · refine ⟨(c - 1) • ν, ?_⟩
      change inner ℝ ((c - 1) • ν) ν < c
      rw [real_inner_smul_left, hsquare, mul_one]
      linarith
    · apply convex_halfSpace_lt _ c
      constructor
      · intro x y; exact inner_add_left _ _ _
      · intro r x; exact real_inner_smul_left _ _ _
    · intro p hp
      rw [hn hp, halfSpace_level hp]
      exact ⟨hν, Subset.rfl⟩
    · intro s z hs
      exact Or.inr (Or.inl ⟨ν, hν, s * c + inner ℝ z ν, affine_halfSpace (by linarith) z ν c,
        fun p hp => hn (transport s z hs p hp)⟩)
  · refine ⟨isOpen_univ, univ_nonempty, convex_univ, by simp, ?_⟩
    intro s z hs
    exact Or.inr (Or.inr (image_univ_of_surjective (affineDilation s z (by linarith)).surjective))

private theorem scalar_invertible (A : ℝ →L[ℝ] ℝ) (hA : A 1 ≠ 0) : A.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (A 1) hA)
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change A 1 * t = A t
  simpa [mul_comm] using (A.map_smul t (1 : ℝ)).symm

/-- Extend a smooth germ by a cutoff supported in its smoothness neighborhood. -/
private theorem smooth_local_extension {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : X → ℝ} {x : X} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf
  let e := (_root_.toEuclidean (E := X))
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp
    (e.symm.continuous.continuousAt (x := e x)
      (show Metric.ball x r ∈ 𝓝 (e.symm (e x)) by simpa using Metric.ball_mem_nhds x hr))
  let b : ContDiffBump (e x) := ⟨s / 2 / 2, s / 2, half_pos (half_pos hs), half_lt_self (half_pos hs)⟩
  let g : X → ℝ := fun y => b (e y) * f y
  refine ⟨g, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ Metric.ball x r
    · exact (b.contDiffAt.comp y e.contDiff.contDiffAt).mul (hball y hy)
    · have hn : (Metric.closedBall (e x) (s / 2))ᶜ ∈ 𝓝 (e y) := by
        apply Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        intro hc
        apply hy
        have : e y ∈ Metric.ball (e x) s := by
          exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hc).trans_lt (half_lt_self hs))
        simpa [e] using hsub this
      have hz : g =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [e.continuous.continuousAt hn] with z hz
        have hz' : b (e z) = 0 := b.zero_of_le_dist (le_of_lt (by simpa [b, Metric.mem_closedBall] using hz))
        simp [g, hz']
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · filter_upwards [e.continuous.continuousAt (Metric.ball_mem_nhds (e x) (half_pos (half_pos hs)))]
      with y hy
    simp [g, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]

private theorem implicit_patch {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X × ℝ → ℝ} {x : X} (hF : ContDiff ℝ ∞ F) (h0 : F (x, 0) = 0)
    (hneg : fderiv ℝ F (x, 0) (0, 1) < 0) :
    ∃ H : X → ℝ, ContDiff ℝ ∞ H ∧ H x = 0 ∧
      (∀ᶠ y in 𝓝 x, F (y, H y) = 0) := by
  let A : X × ℝ → ℝ := fun v => fderiv ℝ F v (0, 1)
  have hAc : Continuous A := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have ha : ∀ᶠ v in 𝓝 (x, 0), A v < 0 :=
    hAc.continuousAt.eventually_lt continuousAt_const hneg
  have inv (v : X × ℝ) (hv : A v < 0) :
      (fderiv ℝ F v ∘L ContinuousLinearMap.inr ℝ X ℝ).IsInvertible :=
    scalar_invertible _ hv.ne
  let hf : ContDiffAt ℝ ∞ F (x, 0) := hF.contDiffAt
  let ψ := hf.implicitFunction (by simp) (inv (x, 0) hneg)
  have hψ : ψ x = 0 := hf.implicitFunction_apply_self _ _
  have hψc := hf.contDiffAt_implicitFunction (by simp) (inv (x, 0) hneg)
  have heq : ∀ᶠ y in 𝓝 x, F (y, ψ y) = 0 := by
    simpa only [h0] using hf.eventually_apply_implicitFunction (by simp) (inv (x, 0) hneg)
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt ψ y := by
    filter_upwards [(hψc.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact hy.continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, A (y, ψ y) < 0 :=
    (continuousAt_id.prodMk hψc.continuousAt).eventually (show {v | A v < 0} ∈ 𝓝 (x, ψ x) by rw [hψ]; exact ha)
  obtain ⟨r, hr, hroot⟩ := Metric.eventually_nhds_iff_ball.mp heq
  -- At nearby points, uniqueness identifies the original branch with the local smooth branch.
  have hsmooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ y := by
    filter_upwards [hc, hnear, Metric.ball_mem_nhds x hr] with y hy hn he
    let hyF : ContDiffAt ℝ ∞ F (y, ψ y) := hF.contDiffAt
    have hyI := inv (y, ψ y) hn
    have hh := hyF.contDiffAt_implicitFunction (by simp) hyI
    apply hh.congr_of_eventuallyEq
    have hz := (continuousAt_id.prodMk hy).eventually
      (hyF.eventually_apply_eq_iff_implicitFunction (by simp) hyI)
    filter_upwards [hz, Metric.isOpen_ball.mem_nhds he] with z hz' hzball
    exact (hz'.mp ((hroot z hzball).trans (hroot y he).symm)).symm
  obtain ⟨H, hH, hHψ⟩ := smooth_local_extension hsmooth
  refine ⟨H, hH, hHψ.self_of_nhds.trans hψ, ?_⟩
  filter_upwards [heq, hHψ] with y hy h
  simpa [h] using hy

private theorem partial_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X × ℝ → ℝ} (hF : Differentiable ℝ F) (x : X) (t : ℝ) :
    deriv (fun s => F (x, s)) t = fderiv ℝ F (x, t) (0, 1) := by
  exact (((hF (x, t)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)).hasDerivAt).deriv

private abbrev ChartCenter (d : ℕ) := Point d × Point d

private def chartEquation {d : ℕ} (f : Point d → ℝ)
    (v : (ChartCenter d × Point d) × ℝ) : ℝ :=
  f (v.1.1.1 + project v.1.1.2 v.1.2 - v.2 • v.1.1.2)

private theorem projection_tangent {d : ℕ} {ν : Point d} (hν : ‖ν‖ = 1) (w : Point d) :
    inner ℝ (project ν w) ν = 0 := by
  rw [project, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν,
    one_pow, mul_one, real_inner_comm ν w, sub_self]

/-- Recenter the implicit equation at a nearby point and normal. The independent
normal parameter keeps the local solution smooth jointly in the chart data.
AKMP L1127–1139 and SZ16 L2818–2832. -/
private theorem reference_patch {d : ℕ} (Ω : Domain d) (f : Point d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hΩ : Ω.interior = {x | f x < 0})
    (hboundary : ∀ p ∈ frontier Ω.interior, f p = 0 ∧ ‖Ω.normal p‖ = 1 ∧
      ∃ c > 0, ∀ v, fderiv ℝ f p v = c * inner ℝ (Ω.normal p) v)
    (p : Point d) (hp : p ∈ frontier Ω.interior) :
    ∃ r > 0, ∃ H : ChartCenter d × Point d → ℝ, ContDiff ℝ ∞ H ∧
      ∀ q ∈ frontier Ω.interior, (q, Ω.normal q) ∈ Metric.ball (p, Ω.normal p) r →
        H ((q, Ω.normal q), 0) = 0 ∧
        (∀ w ∈ Metric.ball 0 r, |H ((q, Ω.normal q), w)| ≤ ‖w‖ / 4) ∧
        ∀ w ∈ Metric.ball 0 r, ∀ t ∈ Ioo (-r) r,
          q + project (Ω.normal q) w - t • Ω.normal q ∈ Ω.interior ↔
            H ((q, Ω.normal q), w) < t := by
  let a : ChartCenter d := (p, Ω.normal p)
  let F := chartEquation f
  let x : ChartCenter d × Point d := (a, 0)
  obtain ⟨hp0, hunit, c, hc, hdf⟩ := hboundary p hp
  have hF : ContDiff ℝ ∞ F := by
    have hi : ContDiff ℝ ∞ (fun v : (ChartCenter d × Point d) × ℝ =>
        inner ℝ v.1.1.2 v.1.2) := ContDiff.inner ℝ (by fun_prop) (by fun_prop)
    exact hf.comp (show ContDiff ℝ ∞ (fun v : (ChartCenter d × Point d) × ℝ =>
      v.1.1.1 + (v.1.2 - inner ℝ v.1.1.2 v.1.2 • v.1.1.2) - v.2 • v.1.1.2) by fun_prop)
  have hx : F (x, 0) = 0 := by simpa [F, x, a, chartEquation, project] using hp0
  have hneg : fderiv ℝ F (x, 0) (0, 1) < 0 := by
    rw [← partial_deriv (hF.differentiable (by simp))]
    have hline : HasDerivAt (fun t : ℝ => p - t • Ω.normal p) (-Ω.normal p) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (Ω.normal p)).const_sub p)
    have hd := (hf.differentiable (by simp) p).hasFDerivAt
    rw [show p = p - (0 : ℝ) • Ω.normal p by simp] at hd
    have hd' : HasDerivAt (fun t => F (x, t))
        (fderiv ℝ f p (-Ω.normal p)) 0 := by
      simpa [F, x, a, chartEquation, project, Function.comp_def] using! hd.comp_hasDerivAt 0 hline
    rw [hd'.deriv, hdf, inner_neg_right, real_inner_self_eq_norm_sq, hunit, one_pow]
    linarith
  obtain ⟨H, hH, hH0, hroot⟩ := implicit_patch hF hx hneg
  have hA : Continuous (fun v => fderiv ℝ F v (0, 1)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨R, hR, hRneg⟩ := Metric.eventually_nhds_iff_ball.mp
    (hA.continuousAt.eventually_lt continuousAt_const hneg)
  have hz0 : ∀ᶠ y in 𝓝 x, |H y| < R :=
    hH.continuous.continuousAt.abs.eventually_lt continuousAt_const (by simpa [hH0] using hR)
  obtain ⟨s, hs, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp (hroot.and hz0)
  let b := min R s
  have hb : 0 < b := lt_min hR hs
  have hant (y : ChartCenter d × Point d) (hy : y ∈ Metric.ball x b) :
      StrictAntiOn (fun t => F (y, t)) (Ioo (-R) R) := by
    have hyR := (Metric.ball_subset_ball (min_le_left R s)) hy
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    · intro u hu
      rw [isOpen_Ioo.interior_eq] at hu
      rw [partial_deriv (hF.differentiable (by simp))]
      apply hRneg
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt] using
        And.intro (Metric.mem_ball.mp hyR) hu
  have hsigned (y : ChartCenter d × Point d) (hy : y ∈ Metric.ball x b)
      (t : ℝ) (ht : t ∈ Ioo (-R) R) : F (y, t) < 0 ↔ H y < t := by
    obtain ⟨hy0, hyH⟩ := hsmall y ((Metric.ball_subset_ball (min_le_right R s)) hy)
    rw [← hy0]
    constructor
    · intro hlt
      by_contra hn
      exact (not_le_of_gt hlt) ((hant y hy).antitoneOn ht (abs_lt.mp hyH) (le_of_not_gt hn))
    · exact (hant y hy) (abs_lt.mp hyH) ht
  have hfirst : fderiv ℝ (fun w => H (a, w)) 0 = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    have hh : ∀ᶠ w in 𝓝 (0 : Point d), H (a, 0) ≤ H (a, w) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Point d) hb] with w hw
      have hy : (a, w) ∈ Metric.ball x b := by
        simpa [x, Metric.mem_ball, Prod.dist_eq, max_lt_iff, hb] using hw
      rw [show H (a, 0) = 0 from hH0]
      apply le_of_not_gt
      intro hwneg
      have hh := (hsigned (a, w) hy 0 ⟨by linarith, hR⟩).mpr hwneg
      have hinside : p + project (Ω.normal p) w ∈ Ω.interior := by
        simpa [F, a, chartEquation, hΩ] using hh
      have h := (reference_support Ω hp).2 hinside
      change inner ℝ (p + project (Ω.normal p) w) (Ω.normal p) < inner ℝ p (Ω.normal p) at h
      simp [inner_add_left, projection_tangent hunit] at h
    exact hh
  let J (y : ChartCenter d × Point d) :=
    fderiv ℝ H y ∘L ContinuousLinearMap.inr ℝ (ChartCenter d) (Point d)
  have hJ (q : ChartCenter d) (w : Point d) :
      fderiv ℝ (fun w => H (q, w)) w = J (q, w) :=
    ((hH.differentiable (by simp) (q, w)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right q w)).fderiv
  have hcJ : Continuous J := by
    exact (ContinuousLinearMap.compL ℝ (Point d) (ChartCenter d × Point d) ℝ).continuous
      |>.comp (hH.continuous_fderiv (by simp)) |>.clm_apply continuous_const
  have hJ0 : J x = 0 := (hJ a 0).symm.trans hfirst
  obtain ⟨u, hu, hsmallJ⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcJ.norm.continuousAt.eventually_lt continuousAt_const (by simp [hJ0] : ‖J x‖ < 1 / 4))
  let r := min b u
  have hr : 0 < r := lt_min hb hu
  refine ⟨r, hr, H, hH, ?_⟩
  intro q hq hqa
  have hmem (w : Point d) (hw : w ∈ Metric.ball 0 r) :
      ((q, Ω.normal q), w) ∈ Metric.ball x r := by
    simpa only [x, Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hqa hw
  have hsign (w : Point d) (hw : w ∈ Metric.ball 0 r) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      q + project (Ω.normal q) w - t • Ω.normal q ∈ Ω.interior ↔
        H ((q, Ω.normal q), w) < t := by
    rw [hΩ]
    exact hsigned _ (Metric.ball_subset_ball (min_le_left b u) (hmem w hw)) t
      ⟨by have := (min_le_left b u).trans (min_le_left R s); linarith [ht.1],
        ht.2.trans_le ((min_le_left b u).trans (min_le_left R s))⟩
  have hzero : H ((q, Ω.normal q), 0) = 0 := by
    have hy := Metric.ball_subset_ball (min_le_left b u) (hmem 0 (Metric.mem_ball_self hr))
    have ht : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
    have he := hsmall _ (Metric.ball_subset_ball (min_le_right R s) hy)
    have hFq : F (((q, Ω.normal q), 0), 0) = 0 := by
      simpa [F, chartEquation, project] using (hboundary q hq).1
    exact (hant _ hy).injOn (abs_lt.mp he.2) ht (he.1.trans hFq.symm)
  refine ⟨hzero, ?_, hsign⟩
  intro w hw
  have hd : Differentiable ℝ (fun w => H ((q, Ω.normal q), w)) :=
    fun w => ((hH.differentiable (by simp) _).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right _ w)).differentiableAt
  have hm := (convex_ball (0 : Point d) r).norm_image_sub_le_of_norm_fderiv_le
    (f := fun w => H ((q, Ω.normal q), w)) (C := (1 / 4 : ℝ))
    (fun _ _ => hd _)
    (fun v hv => by
      rw [hJ]
      exact (hsmallJ _ (Metric.ball_subset_ball (min_le_right b u) (hmem v hv))).le)
    (Metric.mem_ball_self hr) hw
  simpa [hzero, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using hm

private theorem tangent_isometry {d : ℕ} (hd : 2 ≤ d) {ν : Point d} (hν : ‖ν‖ = 1) :
    ∃ E : Point (d - 1) →ₗᵢ[ℝ] Point d,
      LinearMap.range E.toLinearMap = {w | inner ℝ w ν = 0} := by
  let T := (ℝ ∙ ν)ᗮ
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have : Fact (Module.finrank ℝ (Point d) = (d - 1) + 1) :=
    ⟨finrank_euclideanSpace_fin.trans (by omega)⟩
  have hdim : Module.finrank ℝ T = d - 1 := Submodule.finrank_orthogonal_span_singleton hn
  let B := (stdOrthonormalBasis ℝ T).reindex (finCongr hdim)
  let E := T.subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  refine ⟨E, ?_⟩
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    have hv := (B.repr.symm w).property
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv
  · intro hv
    have ht : v ∈ T := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv
    refine ⟨B.repr ⟨v, ht⟩, ?_⟩
    change (B.repr.symm (B.repr ⟨v, ht⟩) : Point d) = v
    rw [B.repr.symm_apply_apply]

private theorem slice_derivative_bound {d : ℕ} (a : ChartCenter d)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) {H : ChartCenter d × Point d → ℝ}
    (hH : ContDiff ℝ ∞ H) (j : ℕ) (z : Point (d - 1)) :
    ‖iteratedFDeriv ℝ j (fun z => H (a, E z)) z‖ ≤ ‖iteratedFDeriv ℝ j H (a, E z)‖ := by
  let L := (LinearIsometry.inr ℝ (ChartCenter d) (Point d)).comp E
  let f : ChartCenter d × Point d → ℝ := fun w => H ((a, 0) + w)
  have hf : ContDiff ℝ ∞ f := hH.comp (by fun_prop)
  have he : (fun z => H (a, E z)) = f ∘ L.toContinuousLinearMap := by
    funext z
    simp [L, f, Function.comp_def]
  rw [he, L.toContinuousLinearMap.iteratedFDeriv_comp_right hf z (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le _ (fun _ => L)).trans_eq
  have hh := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := H) j (a, 0) (L z)
  change ‖iteratedFDeriv ℝ j f (L z)‖ = _
  rw [hh]
  simp [L]

private theorem reference_charts {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ (ρ : ℝ) (M : ℕ → ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ (∀ j, 0 ≤ M j) ∧
      ∀ p ∈ frontier Ω.interior,
        ∃ (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ),
          BoundaryGraph Ω.interior p (Ω.normal p) ρ E h ∧
          (∀ z ∈ Metric.ball 0 ρ, |h z| ≤ ‖z‖ / 4) ∧
          ∀ j : ℕ, ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ j h z‖ ≤ M j := by
  classical
  obtain ⟨f, hf, hΩ, hbd⟩ := Ω.definingFunction
  let S := frontier Ω.interior
  let A (p : Point d) : ChartCenter d := (p, Ω.normal p)
  have hS : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (Ω.bounded.closure.subset frontier_subset_closure)
  obtain ⟨U, hU, hSU, hn⟩ := Ω.smoothNormal
  have hA : ContinuousOn A S :=
    continuousOn_id.prodMk (hn.continuousOn.mono hSU)
  have hK : IsCompact (A '' S) := hS.image_of_continuousOn hA
  choose r hr H hH hpatch using fun p : S => reference_patch Ω f hf hΩ hbd p p.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : S => Metric.ball (A p) (r p))
    (fun _ => Metric.isOpen_ball) (by
      rintro _ ⟨p, hp, rfl⟩
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr ⟨p, hp⟩)⟩)
  -- Choose a common radius before bounding any of the higher derivatives.
  let R := insert (1 : ℝ) (s.image r)
  have hR : R.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ρ := R.min' hR
  have hρR : ρ ∈ R := Finset.min'_mem _ _
  have hρ : 0 < ρ := by
    rcases Finset.mem_insert.mp hρR with he | he
    · rw [he]; norm_num
    · obtain ⟨p, _, h⟩ := Finset.mem_image.mp he
      rw [← h]; exact hr p
  have hρ1 : ρ ≤ 1 := Finset.min'_le R 1 (Finset.mem_insert_self _ _)
  have hρr (p : S) (hp : p ∈ s) : ρ ≤ r p :=
    Finset.min'_le R _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hp))
  let K := (A '' S) ×ˢ Metric.closedBall (0 : Point d) ρ
  have hcK : IsCompact K := hK.prod (isCompact_closedBall _ _)
  have hbound (p : S) (j : ℕ) : ∃ C ≥ 0, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (H p) y‖ ≤ C := by
    obtain ⟨C, hC⟩ := hcK.bddAbove_image (((hH p).continuous_iteratedFDeriv (by simp)).norm.continuousOn)
    exact ⟨max 0 C, le_max_left _ _, fun y hy => (hC (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩
  choose C hC hbound using hbound
  let M (j : ℕ) := ∑ p ∈ s, C p j
  refine ⟨ρ, M, hρ, hρ1, fun j => Finset.sum_nonneg (fun p _ => hC p j), ?_⟩
  intro q hq
  have hz := hs (mem_image_of_mem A hq)
  simp only [mem_iUnion] at hz
  obtain ⟨p, hp, hqp⟩ := hz
  have hqr := hρr p hp
  obtain ⟨hzero, hh, hsign⟩ := hpatch p q hq hqp
  obtain ⟨hν, hsupport⟩ := reference_support Ω hq
  obtain ⟨E, hE⟩ := tangent_isometry hd hν
  let h : Point (d - 1) → ℝ := fun z => H p (A q, E z)
  have hh0 : h 0 = 0 := by simpa [h, A] using hzero
  have hsmooth : ContDiff ℝ ∞ h := (hH p).comp (contDiff_const.prodMk E.toContinuousLinearMap.contDiff)
  have hmem (z : Point (d - 1)) (hz : z ∈ Metric.ball 0 ρ) : E z ∈ Metric.ball 0 (r p) := by
    simpa only [Metric.mem_ball, dist_zero_right, E.norm_map] using
      (Metric.mem_ball.mp hz).trans_le hqr
  have hsmall (z : Point (d - 1)) (hz : z ∈ Metric.ball 0 ρ) : |h z| ≤ ‖z‖ / 4 := by
    simpa [h] using hh _ (hmem z hz)
  have htangent (z : Point (d - 1)) : inner ℝ (E z) (Ω.normal q) = 0 := by
    have hz : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
    change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hz
    rw [hE] at hz
    exact hz
  have hside (z : Point (d - 1)) (hz : z ∈ Metric.ball 0 ρ) (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) :
      q + E z - t • Ω.normal q ∈ Ω.interior ↔ h z < t := by
    have ht' : t ∈ Ioo (-(r p)) (r p) :=
      ⟨(neg_le_neg hqr).trans_lt ht.1, ht.2.trans_le hqr⟩
    have hj : project (Ω.normal q) (E z) = E z := by
      rw [project, ← real_inner_comm (Ω.normal q) (E z), htangent z, zero_smul, sub_zero]
    simpa only [h, A, hj] using hsign _ (hmem z hz) t ht'
  have hjet : fderiv ℝ h 0 = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards [Metric.ball_mem_nhds (0 : Point (d - 1)) hρ] with z hz
    rw [hh0]
    apply le_of_not_gt
    intro hlt
    have hz' := hsupport ((hside z hz 0 ⟨by linarith, hρ⟩).mpr hlt)
    change inner ℝ (q + E z - (0 : ℝ) • Ω.normal q) (Ω.normal q) < _ at hz'
    simp [inner_add_left, htangent z] at hz'
  refine ⟨E, h, ⟨hν, hE, hsmooth, hh0, hjet, ?_, hside⟩, hsmall, ?_⟩
  · intro z hz
    have hnz : ‖z‖ < ρ := by simpa using Metric.mem_ball.mp hz
    linarith [hsmall z hz]
  · intro j z hz
    apply (slice_derivative_bound (A q) E (hH p) j z).trans
    have hz' : E z ∈ Metric.closedBall 0 ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, E.norm_map] using (Metric.mem_ball.mp hz).le
    have hy : (A q, E z) ∈ K := ⟨mem_image_of_mem A hq, hz'⟩
    have hsum : C p j ≤ M j := Finset.single_le_sum (f := fun i => C i j) (fun i _ => hC i j) hp
    exact (hbound p j _ hy).trans hsum

private theorem scaled_chart {d : ℕ} {D : Set (Point d)} {p ν z : Point d}
    {ρ s : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    {M : ℕ → ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 1 ≤ s)
    (hgraph : BoundaryGraph D p ν ρ E h)
    (hsmall : ∀ w ∈ Metric.ball 0 ρ, |h w| ≤ ‖w‖ / 4)
    (hM : ∀ j, ∀ w ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ j h w‖ ≤ M j) :
    BoundaryGraph ((fun x => s • x + z) '' D) (s • p + z) ν ρ E (fun w => s • h (s⁻¹ • w)) ∧
    ∀ j, ∀ w ∈ Metric.ball 0 ρ,
      ‖iteratedFDeriv ℝ j (fun w => s • h (s⁻¹ • w)) w‖ ≤ max 1 (M j) := by
  obtain ⟨hν, hE, hh, hh0, hh1, _, hside⟩ := hgraph
  have hs0 : 0 < s := by linarith
  have hi0 : 0 < s⁻¹ := inv_pos.mpr hs0
  have hi1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  let g : Point (d - 1) → ℝ := fun w => h (s⁻¹ • w)
  have hg : ContDiff ℝ ∞ g := hh.comp (by fun_prop)
  have hnorm (w : Point (d - 1)) : ‖s⁻¹ • w‖ = s⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi0]
  have hmem (w : Point (d - 1)) (hw : w ∈ Metric.ball 0 ρ) : s⁻¹ • w ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hi1).trans_lt (by simpa using hw)
  have hheight (w : Point (d - 1)) (hw : w ∈ Metric.ball 0 ρ) : |s • g w| ≤ ‖w‖ / 4 := by
    rw [smul_eq_mul, abs_mul, abs_of_pos hs0]
    have h := mul_le_mul_of_nonneg_left (hsmall _ (hmem w hw)) hs0.le
    rwa [hnorm, ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at h
  refine ⟨⟨hν, hE, hg.const_smul s, by simp [hh0], ?_, ?_, ?_⟩, ?_⟩
  · change fderiv ℝ (fun w => s • g w) 0 = 0
    rw [fderiv_fun_const_smul (hg.differentiable (by simp) _)]
    change s • fderiv ℝ (fun w => h (s⁻¹ • w)) 0 = 0
    rw [fderiv_comp_smul]
    simp [hh1]
  · intro w hw
    have hn : ‖w‖ < ρ := by simpa using hw
    linarith [hheight w hw]
  · intro w hw t ht
    let e := affineDilation s z hs0.ne'
    have ha : e (p + E (s⁻¹ • w) - (s⁻¹ * t) • ν) = s • p + z + E w - t • ν := by
      change s • (p + E (s⁻¹ • w) - (s⁻¹ * t) • ν) + z = _
      simp only [map_smul, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul,
        ← mul_assoc, one_mul]
      abel
    have ht' : s⁻¹ * t ∈ Ioo (-ρ) ρ := by
      apply abs_lt.mp
      rw [abs_mul, abs_of_pos hi0]
      exact (mul_le_of_le_one_left (abs_nonneg t) hi1).trans_lt (abs_lt.mpr ht)
    rw [← ha]
    change e (p + E (s⁻¹ • w) - (s⁻¹ * t) • ν) ∈ Set.image (⇑e) D ↔ _
    rw [e.injective.mem_set_image, hside _ (hmem w hw) _ ht']
    change h (s⁻¹ • w) < s⁻¹ * t ↔ s * h (s⁻¹ • w) < t
    rw [← mul_lt_mul_iff_right₀ hs0, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  · intro j w hw
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hn : ‖w‖ < ρ := by simpa using hw
      exact (hheight w hw).trans ((by linarith : ‖w‖ / 4 ≤ 1).trans (le_max_left _ _))
    | succ j =>
      change ‖iteratedFDeriv ℝ (j + 1) (fun w => s • g w) w‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hg.of_le (by simp)).contDiffAt]
      change ‖s • iteratedFDeriv ℝ (j + 1) (fun w => h (s⁻¹ • w)) w‖ ≤ _
      rw [iteratedFDeriv_comp_const_smul _ (hh.of_le (by simp))]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, abs_of_nonneg (pow_nonneg hi0.le _)]
      rw [← mul_assoc, pow_succ']
      rw [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hi0.le hi1)).trans
        (hM _ _ (hmem w hw))).trans (le_max_right _ _)

/-- Uniform inward graph charts for the fixed-scale class. AKMP L1127–1139,
SZ16 L773–778 and L2818–2832. -/
public theorem DomainClassCharts.proof : DomainClassCharts.Stmt := by
  intro d Ω hd
  obtain ⟨ρ, M, hρ, hρ1, _, href⟩ := reference_charts Ω hd
  refine ⟨ρ, fun j => max 1 (M j), hρ, hρ1, fun _ => zero_le_one.trans (le_max_left _ _), ?_⟩
  intro D n hD p hp
  rcases hD with ⟨s, hs, z, rfl, hn⟩ | ⟨ν, hν, a, rfl, hn⟩ | rfl
  · let e := affineDilation s z (by linarith)
    have hp' : p ∈ e '' frontier Ω.interior := by rwa [e.image_frontier]
    obtain ⟨q, hq, rfl⟩ := hp'
    have hnormal := hn hp
    change n (e q) = Ω.normal (e.symm (e q)) at hnormal
    rw [e.symm_apply_apply] at hnormal
    rw [hnormal]
    obtain ⟨E, h, hG, hh, hb⟩ := href q hq
    exact ⟨E, _, scaled_chart hρ hρ1 hs hG hh hb⟩
  · rw [hn hp]
    obtain ⟨E, hE⟩ := tangent_isometry hd hν
    have hlevel := halfSpace_level hp
    have hνν : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    refine ⟨E, fun _ => 0, ⟨hν, hE, contDiff_const, rfl, by simp, ?_, ?_⟩, ?_⟩
    · intro w hw
      simpa using half_pos hρ
    · intro w hw t ht
      have hEt : E w ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨w, rfl⟩
      rw [hE] at hEt
      change inner ℝ (E w) ν = 0 at hEt
      change inner ℝ (p + E w - t • ν) ν < a ↔ 0 < t
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, hEt, hlevel, hνν, add_zero, mul_one]
      exact sub_lt_self_iff _
    · intro j w hw
      cases j with
      | zero => simp [zero_le_one.trans (le_max_left 1 (M 0))]
      | succ j =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
        simpa only [Pi.zero_apply, norm_zero] using zero_le_one.trans (le_max_left 1 (M (j + 1)))
  · simp at hp

end BoundaryLayers
