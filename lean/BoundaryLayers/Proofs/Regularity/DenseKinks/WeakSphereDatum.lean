/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereFlow
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Weak tangential differentiation by rotations on the sphere. -/

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal BigOperators ContDiff

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ} {Ω : Domain d}

private theorem ae_on_boundary :
    ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem smooth_lipschitz_sphere (hd : 2 ≤ d)
    (hball : Ω.interior = Metric.ball 0 1) {φ : Point d → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∃ C : ℝ≥0, LipschitzOnWith C φ (boundary Ω) := by
  obtain ⟨hb, _⟩ := KinkBallNormal.proof Ω hd hball
  have hC := (isCompact_closedBall (0 : Point d) 1).bddAbove_image
    (hφ.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨C, hC⟩ := hC
  refine ⟨Real.toNNReal C, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hsub : boundary Ω ⊆ Metric.closedBall 0 1 := hb ▸ Metric.sphere_subset_closedBall
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall (0 : Point d) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hφ.differentiable one_ne_zero z)
    (fun z hz => (hC (mem_image_of_mem _ hz)).trans (Real.le_coe_toNNReal _))
    (hsub hy) (hsub hx)

private theorem scalar_sphere_derivative (hd : 2 ≤ d)
    (hball : Ω.interior = Metric.ball 0 1) (i j : Fin d)
    {f : Point d → ℝ} {C : ℝ≥0} (hf : LipschitzOnWith C f (boundary Ω))
    (hdf : ∀ᵐ x ∂surface Ω, DifferentiableWithinAt ℝ f (boundary Ω) x) :
    ∃ g : Point d → ℝ, MemLp g ⊤ (surface Ω) ∧
      ∀ φ : Point d → ℝ, ContDiff ℝ 1 φ →
        (∫ x, g x * φ x ∂surface Ω) =
          -(∫ x, f x * fderiv ℝ φ x (tangent (Ω.normal x) i j) ∂surface Ω) := by
  let μ := surface Ω
  let : IsFiniteMeasure μ := BdryError.surfaceFinite Ω hd
  obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
  let R := sphereFlow i j
  let q (u : Point d → ℝ) (t : ℝ) (x : Point d) := t⁻¹ * (u (R t x) - u x)
  let g (x : Point d) := deriv (fun t => f (R t x)) 0
  have he (t : ℝ) {x : Point d} (hx : x ∈ boundary Ω) : R t x ∈ boundary Ω :=
    (sphereFlow_boundary hd hball i j t).2 hx
  have hm {u : Point d → ℝ} (hu : ContinuousOn u (boundary Ω)) :
      AEStronglyMeasurable u μ :=
    hu.aestronglyMeasurable isClosed_frontier.measurableSet
  have hqmeas {u : Point d → ℝ} (hu : ContinuousOn u (boundary Ω)) (t : ℝ) :
      AEStronglyMeasurable (q u t) μ := by
    apply hm
    exact continuousOn_const.mul ((hu.comp (R t).continuous.continuousOn (fun _ hx => he t hx)).sub hu)
  have hqbound {u : Point d → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u (boundary Ω))
      (t : ℝ) {x : Point d} (hx : x ∈ boundary Ω) :
      ‖q u t x‖ ≤ L * ‖tangentGenerator i j‖ := by
    have hx₁ : ‖x‖ = 1 := by simpa only [hb, Metric.mem_sphere, dist_zero_right] using hx
    have hR := (sphereFlow_lipschitz i j x).dist_le_mul t 0
    rw [sphereFlow_zero, Real.dist_eq, sub_zero] at hR
    change dist (R t x) x ≤ (‖tangentGenerator i j‖ * ‖x‖) * |t| at hR
    rw [hx₁, mul_one] at hR
    have hl := (hu.dist_le_mul _ (he t hx) _ hx).trans
      (mul_le_mul_of_nonneg_left hR L.coe_nonneg)
    rw [Real.dist_eq] at hl
    by_cases ht : t = 0
    · simp [q, ht, mul_nonneg L.coe_nonneg (norm_nonneg _)]
    dsimp only [q]
    rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |t|⁻¹ * |u (R t x) - u x| ≤ |t|⁻¹ * (L * (‖tangentGenerator i j‖ * |t|)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = L * ‖tangentGenerator i j‖ := by field_simp [abs_ne_zero.mpr ht]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun t => q f t x) (𝓝[≠] 0) (𝓝 (g x)) := by
    filter_upwards [hdf, ae_on_boundary (Ω := Ω)] with x hx hb₀
    obtain ⟨F, hF⟩ := hx
    have hR := (sphereFlow_hasDerivAt i j 0 x)
    have hr : DifferentiableAt ℝ (fun t => f (R t x)) 0 := by
      apply (hF.comp_hasDerivAt_of_eq 0 hR (Eventually.of_forall (fun t => he t hb₀))
        (sphereFlow_zero i j x).symm).differentiableAt
    simpa only [g, q, R, zero_add, sphereFlow_zero, smul_eq_mul] using
      hr.hasDerivAt.tendsto_slope_zero
  have hgm := aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
    (hqmeas hf.continuousOn) hlim
  have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ C * ‖tangentGenerator i j‖ := by
    filter_upwards [hlim, ae_on_boundary (Ω := Ω)] with x hx hb₀
    exact le_of_tendsto hx.norm (Eventually.of_forall fun t => hqbound hf t hb₀)
  refine ⟨g, memLp_top_of_bound hgm _ hgb, fun φ hφ => ?_⟩
  obtain ⟨L, hL⟩ := smooth_lipschitz_sphere hd hball hφ
  have hbounded {u : Point d → ℝ} (hu : ContinuousOn u (boundary Ω)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ boundary Ω, ‖u x‖ ≤ M := by
    have hc : IsCompact (boundary Ω) := hb ▸ isCompact_sphere 0 1
    obtain ⟨M, hM⟩ := hc.bddAbove_image hu.norm
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  obtain ⟨M, hM₀, hM⟩ := hbounded hf.continuousOn
  obtain ⟨N, hN₀, hN⟩ := hbounded hφ.continuous.continuousOn
  let F (t : ℝ) := ∫ x, q f t x * φ x ∂μ
  let G (t : ℝ) := ∫ x, f x * q φ (-t) x ∂μ
  have hF : Tendsto F (𝓝[≠] 0) (𝓝 (∫ x, g x * φ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * ‖tangentGenerator i j‖ * N)
      (Eventually.of_forall fun t => (hqmeas hf.continuousOn t).mul (hm hφ.continuous.continuousOn))
      (Eventually.of_forall fun t => ?_) (integrable_const _) ?_
    · filter_upwards [ae_on_boundary (Ω := Ω)] with x hx
      rw [norm_mul]
      exact mul_le_mul (hqbound hf t hx) (hN x hx) (norm_nonneg _) (by positivity)
    · filter_upwards [hlim] with x hx
      exact hx.mul tendsto_const_nhds
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      exact ht.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0} : Set ℝ)ᶜ from self_mem_nhdsWithin).mono
        fun t ht => by simpa using ht⟩
  have hG : Tendsto G (𝓝[≠] 0)
      (𝓝 (∫ x, f x * fderiv ℝ φ x (tangent (Ω.normal x) i j) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * (L * ‖tangentGenerator i j‖))
      (Eventually.of_forall fun t => (hm hf.continuousOn).mul (hqmeas hφ.continuous.continuousOn (-t)))
      (Eventually.of_forall fun t => ?_) (integrable_const _) ?_
    · filter_upwards [ae_on_boundary (Ω := Ω)] with x hx
      rw [norm_mul]
      exact mul_le_mul (hM x hx) (hqbound hL (-t) hx) (norm_nonneg _) hM₀
    · filter_upwards [ae_on_boundary (Ω := Ω)] with x hx
      have hR := sphereFlow_hasDerivAt i j 0 x
      have hp := ((hφ.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hR
        (sphereFlow_zero i j x).symm).tendsto_slope_zero
      have hp' : Tendsto (fun t => q φ t x) (𝓝[≠] 0)
          (𝓝 (fderiv ℝ φ x (tangent (Ω.normal x) i j))) := by
        simpa only [q, R, zero_add, sphereFlow_zero, Function.comp_apply, smul_eq_mul, hn x hx] using hp
      exact tendsto_const_nhds.mul (hp'.comp hneg)
  have hFG (t : ℝ) : F t = -G t := by
    have hcomp :
        (∫ x, f (R t x) * φ x ∂μ) = ∫ x, f x * φ (R (-t) x) ∂μ := by
      have h := (sphereFlow_surface hd hball i j t).integral_comp
        (R t).toHomeomorph.measurableEmbedding (fun x => f x * φ (R (-t) x))
      simpa only [R, ← sphereFlow_add, neg_add_cancel, sphereFlow_zero] using h
    have hi (u : Point d → ℝ) (hu : ContinuousOn u (boundary Ω)) : Integrable u μ := by
      obtain ⟨P, _, hP⟩ := hbounded hu
      exact (memLp_top_of_bound (hm hu) P
        ((ae_on_boundary (Ω := Ω)).mono fun x hx => hP x hx)).integrable (by simp)
    have hCφ := hφ.continuous.continuousOn (s := boundary Ω)
    have hCf := hf.continuousOn
    unfold F G
    have hm' (a b c : ℝ) : b * (a * c) = a * (b * c) := by ring
    simp only [q, mul_sub, sub_mul, mul_assoc, hm' (a := (-t)⁻¹)]
    change (∫ x, t⁻¹ * (f (R t x) * φ x) - t⁻¹ * (f x * φ x) ∂μ) =
      -(∫ x, (-t)⁻¹ * (f x * φ (R (-t) x)) - (-t)⁻¹ * (f x * φ x) ∂μ)
    rw [integral_sub, integral_sub]
    · rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hcomp, inv_neg]
      ring
    all_goals
      apply hi
      first
      | exact continuousOn_const.mul (hCf.mul hCφ)
      | exact continuousOn_const.mul ((hCf.comp (R t).continuous.continuousOn (fun _ hx => he t hx)).mul hCφ)
      | exact continuousOn_const.mul (hCf.mul (hCφ.comp (R (-t)).continuous.continuousOn (fun _ hx => he _ hx)))
  exact tendsto_nhds_unique hF (hG.neg.congr fun t => (hFG t).symm)

/-- A Lipschitz representative that is differentiable along the sphere almost
everywhere determines a bounded weak tangential datum. -/
public theorem weak_sphere_datum (hd : 2 ≤ d)
    (hball : Ω.interior = Metric.ball 0 1) {m : ℕ}
    {v gbar : Point d → Vec (NeumannIndex d m)}
    {C : ℝ≥0} (hv : LipschitzOnWith C v (boundary Ω))
    (hvg : v =ᵐ[surface Ω] gbar)
    (hdf : ∀ᵐ x ∂surface Ω, DifferentiableWithinAt ℝ v (boundary Ω) x) :
    ∃ h, WeakTangentialDatum Ω gbar h := by
  classical
  let μ := surface Ω
  let : IsFiniteMeasure μ := BdryError.surfaceFinite Ω hd
  have hs (i j : Fin d) (α : Fin m) :=
    scalar_sphere_derivative hd hball i j
      (((EuclideanSpace.proj (𝕜 := ℝ) (i, j, α)).lipschitzWith).comp_lipschitzOnWith hv)
      (hdf.mono fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) (i, j, α)).differentiableAt
        |>.comp_differentiableWithinAt x hx)
  choose Q hQ hQeq using hs
  let h : Field d m := fun x => vec (fun α => ∑ i, ∑ j, Q i j α x)
  have hh : MemLp h ⊤ μ := by
    apply MemLp.of_eval_piLp
    intro α
    exact memLp_finsetSum Finset.univ (fun i _ =>
      memLp_finsetSum Finset.univ (fun j _ => hQ i j α))
  refine ⟨h, hh, fun φ hφ => ?_⟩
  have hφα (α : Fin m) : ContDiff ℝ 1 (fun x => φ x α) :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp (hφ.of_le (by simp))
  have hPhiBound (α : Fin m) : MemLp (fun x => φ x α) ⊤ μ := by
    obtain ⟨hb, _⟩ := KinkBallNormal.proof Ω hd hball
    have hK : IsCompact (boundary Ω) := hb ▸ isCompact_sphere _ _
    obtain ⟨P, hP⟩ := hK.bddAbove_image (hφα α).continuous.norm.continuousOn
    exact memLp_top_of_bound (hφα α).continuous.aestronglyMeasurable P
      ((ae_on_boundary (Ω := Ω)).mono fun x hx => hP (mem_image_of_mem _ hx))
  let L (i j : Fin d) (α : Fin m) (x : Point d) := Q i j α x * φ x α
  let R (i j : Fin d) (α : Fin m) (x : Point d) :=
    v x (i, j, α) * (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α
  have hL (i j : Fin d) (α : Fin m) : Integrable (L i j α) μ := by
    have htop : MemLp (L i j α) ⊤ μ := (hQ i j α).mul (hPhiBound α)
    exact htop.integrable le_top
  have hR (i j : Fin d) (α : Fin m) : Integrable (R i j α) μ := by
    obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
    have hc : ContinuousOn (R i j α) (boundary Ω) := by
      have h1φ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hφ' : Continuous (fderiv ℝ φ) := h1φ.continuous_fderiv one_ne_zero
      have hV := (EuclideanSpace.proj (𝕜 := ℝ) (i, j, α)).continuous.comp_continuousOn hv.continuousOn
      have hT : Continuous (fun x : Point d => tangent x i j) := by
        rw [show (fun x : Point d => tangent x i j) = ⇑(tangentGenerator i j) from
          funext fun x => (tangentGenerator_apply i j x).symm]
        exact (tangentGenerator i j).continuous
      have hF := ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp
        (hφ'.clm_apply hT)).continuousOn (s := boundary Ω)
      exact (hV.mul hF).congr fun x hx => by simp [R, hn x hx]
    have hK : IsCompact (boundary Ω) := hb ▸ isCompact_sphere _ _
    obtain ⟨P, hP⟩ := hK.bddAbove_image hc.norm
    have hm : AEStronglyMeasurable (R i j α) μ :=
      hc.aestronglyMeasurable isClosed_frontier.measurableSet
    exact (memLp_top_of_bound hm P
      ((ae_on_boundary (Ω := Ω)).mono fun x hx => hP (mem_image_of_mem _ hx))).integrable le_top
  have hEq (i j : Fin d) (α : Fin m) : (∫ x, L i j α x ∂μ) = -(∫ x, R i j α x ∂μ) := by
    have h := hQeq i j α (fun x => φ x α) (hφα α)
    have hproj (x : Point d) :
        fderiv ℝ (fun x => φ x α) x =
          (EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ φ x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    simpa only [L, R, hproj, ContinuousLinearMap.comp_apply, EuclideanSpace.proj, Function.comp_apply,
        PiLp.proj_apply] using h
  have hL' (x : Point d) : inner ℝ (h x) (φ x) = ∑ i, ∑ j, ∑ α, L i j α x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, h, vec,
      L, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => mul_comm _ _
  unfold neumannBoundary
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, zero_sub]
  rw [show (∫ x, inner ℝ (h x) (φ x) ∂μ) = ∫ x, ∑ i, ∑ j, ∑ α, L i j α x ∂μ by simp_rw [hL']]
  have hRight : (∫ x, ∑ i, ∑ j, ∑ α, gbar x (i, j, α) *
      (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α ∂μ) =
      ∫ x, ∑ i, ∑ j, ∑ α, R i j α x ∂μ := integral_congr_ae (hvg.mono fun x hx => by simp [R, hx])
  rw [hRight]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun α _ => hL i j α),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun α _ => hR i j α)]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun α _ => hL _ j α),
    integral_finsetSum _ (fun α _ => hL _ _ α),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun α _ => hR _ j α),
    integral_finsetSum _ (fun α _ => hR _ _ α), hEq, Finset.sum_neg_distrib]

end BoundaryLayers.DenseKinks
