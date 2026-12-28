/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.WeakDiscontinuity
public import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereWeakLimit
import all BoundaryLayers.Proofs.Regularity.DenseKinks.SphereWeakLimit
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Passage from the weak surface test to its frozen tangent-plane pairing. -/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology NNReal ENNReal BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ} {Ω : Domain (D + 1)}

private theorem smooth_scalar_embed {ψ : Point (D + 1) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ x • (basis (0 : Fin 1))) :=
  hψ.smul contDiff_const

private theorem test_scalar_deriv {ψ : Point (D + 1) → ℝ} (hψ : Differentiable ℝ ψ)
    (p x w : Point (D + 1)) (r : ℝ) :
    fderiv ℝ (fun y => ψ (r⁻¹ • (y - p)) • basis (0 : Fin 1)) x w 0 =
      r⁻¹ * fderiv ℝ ψ (r⁻¹ • (x - p)) w := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).const_smul r⁻¹
  have hj := ((hψ (r⁻¹ • (x - p))).hasFDerivAt.comp x h).smul_const (basis (0 : Fin 1))
  rw [show fderiv ℝ (fun y => ψ (r⁻¹ • (y - p)) • basis (0 : Fin 1)) x = _ from hj.fderiv]
  simp [basis]

private theorem sphere_continuous_integrable (hd : 2 ≤ D + 1)
    (hball : Ω.interior = Metric.ball 0 1) {f : Point (D + 1) → ℝ}
    (hf : ContinuousOn f (boundary Ω)) : Integrable f (surface Ω) := by
  let : IsFiniteMeasure (surface Ω) := BdryError.surfaceFinite Ω hd
  obtain ⟨hb, _⟩ := KinkBallNormal.proof Ω hd hball
  have hk : IsCompact (boundary Ω) := hb ▸ isCompact_sphere _ _
  obtain ⟨C, hC⟩ := hk.bddAbove_image hf.norm
  have hm : AEStronglyMeasurable f (surface Ω) :=
    hf.aestronglyMeasurable isClosed_frontier.measurableSet
  exact (memLp_top_of_bound hm C ((BdryError.boundaryAE Ω).mono
    fun x hx => hC (mem_image_of_mem _ hx))).integrable le_top

/-- After removing the constant array by tangential integration by parts, the
weak Neumann load is the negative of the rescaled increment pairing. -/
public theorem sphere_neumann_test_identity (hD : 1 ≤ D) (hball : Ω.interior = Metric.ball 0 1)
    {gbar v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)}
    (hv : ContinuousDatum Ω gbar v)
    {ψ : Point (D + 1) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (p : Point (D + 1)) (r : ℝ) :
    neumannBoundary Ω 0 gbar (fun y => ψ (r⁻¹ • (y - p)) • basis (0 : Fin 1)) =
      -(∫ x, ∑ i, ∑ j, (r⁻¹ • (v x - v p)) (i, j, 0) *
        fderiv ℝ ψ (r⁻¹ • (x - p)) (tangent (Ω.normal x) i j) ∂surface Ω) := by
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨_, hnorm⟩ := KinkBallNormal.proof Ω hd hball
  let φ (x : Point (D + 1)) := ψ (r⁻¹ • (x - p)) • basis (0 : Fin 1)
  let T (i j : Fin (D + 1)) (x : Point (D + 1)) :=
    fderiv ℝ ψ (r⁻¹ • (x - p)) (tangent (Ω.normal x) i j)
  have hsφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    smooth_scalar_embed (hψ.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub (contDiff_const (c := p)))))
  have hT (i j : Fin (D + 1)) : ContinuousOn (T i j) (boundary Ω) := by
    have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have h := (h1.continuous_fderiv one_ne_zero).comp
      ((continuous_const (y := r⁻¹)).smul (continuous_id.sub (continuous_const (y := p))))
    have ht : Continuous (fun x : Point (D + 1) => tangent x i j) := by
      rw [show (fun x : Point (D + 1) => tangent x i j) = ⇑(tangentGenerator i j) from
        funext fun x => (tangentGenerator_apply i j x).symm]
      exact (tangentGenerator i j).continuous
    exact (h.clm_apply ht).continuousOn.congr (fun x hx => by simp [T, hnorm x hx])
  have hconst (i j : Fin (D + 1)) :
      (∫ x, v p (i, j, 0) * (r⁻¹ * T i j x) ∂surface Ω) = 0 := by
    let u : Field (D + 1) 1 := fun _ => v p (i, j, 0) • basis (0 : Fin 1)
    have h := TangentialGreen.proof Ω hd i j u φ
      ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
      ⟨univ, isOpen_univ, subset_univ _, hsφ.contDiffOn⟩
    have hφ₀ (x : Point (D + 1)) : (fderiv ℝ φ x (tangent (Ω.normal x) i j)) 0 = r⁻¹ * T i j x :=
      test_scalar_deriv (hψ.differentiable (by simp)) p x _ r
    simpa [u, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_one, basis, hφ₀,
      mul_comm] using h.2.2
  have hV (i j : Fin (D + 1)) :
      Integrable (fun x => v x (i, j, 0) * (r⁻¹ * T i j x)) (surface Ω) := by
    apply sphere_continuous_integrable hd hball
    exact ((EuclideanSpace.proj (i, j, (0 : Fin 1))).continuous.comp_continuousOn hv.1).mul
      ((hT i j).const_mul _)
  have hC (i j : Fin (D + 1)) :
      Integrable (fun x => v p (i, j, 0) * (r⁻¹ * T i j x)) (surface Ω) :=
    sphere_continuous_integrable hd hball ((hT i j).const_mul _ |>.const_mul _)
  have hQ (i j : Fin (D + 1)) :
      (∫ x, (r⁻¹ • (v x - v p)) (i, j, 0) * T i j x ∂surface Ω) =
        ∫ x, v x (i, j, 0) * (r⁻¹ * T i j x) ∂surface Ω := by
    have hE (x : Point (D + 1)) : (r⁻¹ • (v x - v p)) (i, j, 0) * T i j x =
        v x (i, j, 0) * (r⁻¹ * T i j x) - v p (i, j, 0) * (r⁻¹ * T i j x) := by
      rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    simp_rw [hE]
    rw [integral_sub (hV i j) (hC i j), hconst, sub_zero]
  unfold neumannBoundary
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, zero_sub, Fin.sum_univ_one]
  congr 1
  have hleft :
      (∫ x, ∑ i, ∑ j, gbar x (i, j, 0) *
        fderiv ℝ φ x (tangent (Ω.normal x) i j) 0 ∂surface Ω) =
      ∫ x, ∑ i, ∑ j, v x (i, j, 0) * (r⁻¹ * T i j x) ∂surface Ω := by
    apply integral_congr_ae
    filter_upwards [hv.2] with x hx
    simp only [← hx, show ∀ i j, fderiv ℝ φ x (tangent (Ω.normal x) i j) 0 = r⁻¹ * T i j x
      from fun i j => test_scalar_deriv (hψ.differentiable (by simp)) p x _ r]
  rw [hleft]
  have hR (i j : Fin (D + 1)) :
      Integrable (fun x => (r⁻¹ • (v x - v p)) (i, j, 0) * T i j x) (surface Ω) := by
    convert (hV i j).sub (hC i j) using 1
    funext x
    simp only [Pi.sub_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hV i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hR i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hV _ j), integral_finsetSum _ (fun j _ => hR _ j), hQ]

/-- The rescaled means of ambient tests converge to their tangent-plane means. -/
public theorem sphere_test_mean_limit (hD : 1 ≤ D) {p : Point (D + 1)} {ρ : ℝ}
    (hρ : 0 < ρ)
    {e : Point ((D + 1) - 1) →ₗᵢ[ℝ] Point (D + 1)}
    {h : Point ((D + 1) - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior p p ρ e h)
    {ψ : Point (D + 1) → ℝ} (hψ : Continuous ψ) (hK : tsupport ψ ⊆ Metric.ball 0 1) :
    Tendsto (fun r : ℝ => (r ^ D)⁻¹ * ∫ x, ψ (r⁻¹ • (x - p)) ∂surface Ω)
      (𝓝[>] 0) (𝓝 (∫ z in Metric.ball 0 1, ψ (e z))) := by
  let γ (z : Point ((D + 1) - 1)) := p + e z - h z • p
  let J (z : Point ((D + 1) - 1)) := √(1 + ‖fderiv ℝ h z‖ ^ 2)
  let μ := volume.restrict (Metric.ball (0 : Point ((D + 1) - 1)) 1)
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ρ := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (gt_mem_nhds hρ)] with r hr hrρ
    exact ⟨hr, hrρ⟩
  let F (r : ℝ) (z : Point ((D + 1) - 1)) := J (r • z) * ψ (r⁻¹ • (γ (r • z) - p))
  have hEq : (fun r => (r ^ D)⁻¹ * ∫ x, ψ (r⁻¹ • (x - p)) ∂surface Ω) =ᶠ[𝓝[>] 0]
      (fun r => ∫ z, F r z ∂μ) := by
    filter_upwards [hs] with r hr
    have hsup (x : Point (D + 1)) (_ : x ∈ boundary Ω) (hx : x ∉ Metric.ball p r) :
        ψ (r⁻¹ • (x - p)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hh := hK h
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr.1),
        inv_mul_lt_iff₀ hr.1, mul_one] at hh
      exact hx (by rwa [Metric.mem_ball, dist_eq_norm])
    rw [graph_integral_dilate hD hρ hr.1 hr.2.le hg hsup, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hr.1.ne'), one_mul]
  have hJ : Continuous J := Real.continuous_sqrt.comp (continuous_const.add
    ((hg.2.2.1.continuous_fderiv (by simp)).norm.pow 2))
  have hγ : Continuous γ := (continuous_const.add e.continuous).sub
    (hg.2.2.1.continuous.smul continuous_const)
  have hJ₀ : J 0 = 1 := by simp [J, hg.2.2.2.2.1]
  obtain ⟨CJ, hCJ⟩ := (isCompact_closedBall (0 : Point ((D + 1) - 1)) ρ).bddAbove_image hJ.norm.continuousOn
  have hKc := (isCompact_closedBall (0 : Point (D + 1)) 1).of_isClosed_subset
    (isClosed_tsupport ψ) (hK.trans Metric.ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hKc.bddAbove_image hψ.norm.continuousOn
  have hψB (x : Point (D + 1)) : ‖ψ x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport ψ
    · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (measure_ball_lt_top : volume (Metric.ball (0 : Point ((D + 1) - 1)) 1) < ⊤).ne
  apply Tendsto.congr' hEq.symm
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => max CJ 0 * max M 0)
    (Eventually.of_forall fun r => ?_) (hs.mono fun r hr => ?_) (integrable_const _)
    (Eventually.of_forall fun z => ?_)
  · have hr : Continuous (fun z : Point ((D + 1) - 1) => r • z) := continuous_const_smul r
    exact ((hJ.comp hr).mul (hψ.comp ((continuous_const (y := r⁻¹)).smul
      ((hγ.comp hr).sub (continuous_const (y := p)))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with z hz
    have hz' : r • z ∈ Metric.closedBall 0 ρ := by
      have hn : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      exact ((mul_lt_of_lt_one_right hr.1 hn).trans hr.2).le
    rw [show ‖F r z‖ = _ from norm_mul _ _]
    exact mul_le_mul ((hCJ (mem_image_of_mem _ hz')).trans (le_max_left _ _))
      (hψB _) (norm_nonneg _) (le_max_right _ _)
  · have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have htz : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using ht.smul_const z
    have hJp : Tendsto (fun r : ℝ => J (r • z)) (𝓝[>] 0) (𝓝 1) :=
      hJ₀ ▸ (hJ.continuousAt.tendsto.comp htz)
    have hRay : Tendsto (fun r : ℝ => r⁻¹ • (γ (r • z) - p)) (𝓝[>] 0) (𝓝 (e z)) :=
      chart_ray_limit (p := p) (e := e) (hg.2.2.1.of_le (by simp)) hg.2.2.2.1 hg.2.2.2.2.1 z
    simpa only [F, one_mul, Function.comp_apply] using hJp.mul (hψ.continuousAt.tendsto.comp hRay)

end BoundaryLayers.DenseKinks
