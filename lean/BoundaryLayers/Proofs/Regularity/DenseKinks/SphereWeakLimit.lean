/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereChart
import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereFlow
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence of the rescaled integrals in the weak blow-up. -/

open Filter Set MeasureTheory
open scoped Topology NNReal BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ} {Ω : Domain (D + 1)}

private theorem chart_ray_limit {p : Point (D + 1)}
    {e : Point ((D + 1) - 1) →ₗᵢ[ℝ] Point (D + 1)}
    {h : Point ((D + 1) - 1) → ℝ} (hh : ContDiff ℝ 1 h) (h₀ : h 0 = 0)
    (h₁ : fderiv ℝ h 0 = 0) (z : Point ((D + 1) - 1)) :
    Tendsto (fun r : ℝ => r⁻¹ • (p + e (r • z) - h (r • z) • p - p))
      (𝓝[>] 0) (𝓝 (e z)) := by
  have hl : HasDerivAt (fun r : ℝ => r • z) z 0 :=
    by simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
  have hd : HasDerivAt (fun r : ℝ => h (r • z)) 0 0 := by
    have hd := (hh.differentiable one_ne_zero 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    change HasDerivAt (fun r : ℝ => h (r • z)) _ 0 at hd
    simpa only [h₁, zero_apply] using hd
  have hh' : Tendsto (fun r : ℝ => r⁻¹ * h (r • z)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, zero_smul, h₀, sub_zero, smul_eq_mul] using hd.tendsto_slope_zero_right
  have he : (fun r : ℝ => r⁻¹ • (p + e (r • z) - h (r • z) • p - p)) =ᶠ[𝓝[>] 0]
      fun r => e z - (r⁻¹ * h (r • z)) • p := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
    rw [show p + e (r • z) - h (r • z) • p - p = e (r • z) - h (r • z) • p by abel,
      map_smul, smul_sub, inv_smul_smul₀ (ne_of_gt hr), smul_smul]
  have hlim : Tendsto (fun r : ℝ => e z - (r⁻¹ * h (r • z)) • p) (𝓝[>] 0) (𝓝 (e z)) := by
    simpa only [zero_smul, sub_zero] using (tendsto_const_nhds (x := e z)).sub (hh'.smul_const p)
  exact hlim.congr' he.symm

/-- The weakly tested cone increment on the surface converges to its frozen
tangent-plane value. This form keeps the rescaling in the integrand. -/
public theorem sphere_weak_increment_limit (hD : 1 ≤ D)
    (hball : Ω.interior = Metric.ball 0 1)
    {k : PhaseMode (D + 1)} (hn : ‖direction k‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {e : Point ((D + 1) - 1) →ₗᵢ[ℝ] Point (D + 1)}
    {h : Point ((D + 1) - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior (direction k) (direction k) ρ e h)
    {v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)} {C : ℝ≥0}
    (hv : LipschitzOnWith C v (boundary Ω))
    {E : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)}
    (hE : ConeExpansion Ω v k (direction k) E)
    {ψ : Point (D + 1) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hK : tsupport ψ ⊆ Metric.ball 0 1) :
    ∃ L : Point (D + 1) →L[ℝ] Vec (NeumannIndex (D + 1) 1),
      let p := direction k
      Tendsto (fun r : ℝ => (r ^ D)⁻¹ *
        ∫ x, ∑ i, ∑ j, (r⁻¹ • (v x - v p)) (i, j, 0) *
          fderiv ℝ ψ (r⁻¹ • (x - p)) (tangent (Ω.normal x) i j) ∂surface Ω)
        (𝓝[>] 0)
        (𝓝 (∫ z in Metric.ball 0 1, ∑ i, ∑ j,
          (L (e z) + ‖e z‖ • E (‖e z‖⁻¹ • e z)) (i, j, 0) *
            fderiv ℝ ψ (e z) (tangent p i j))) := by
  let p := direction k
  let γ (z : Point ((D + 1) - 1)) := p + e z - h z • p
  let J (z : Point ((D + 1) - 1)) := √(1 + ‖fderiv ℝ h z‖ ^ 2)
  let μ := volume.restrict (Metric.ball (0 : Point ((D + 1) - 1)) 1)
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨hb, hnormal⟩ := KinkBallNormal.proof Ω hd hball
  have hp : p ∈ boundary Ω := by rw [hb, Metric.mem_sphere, dist_zero_right, hn]
  obtain ⟨L, hL⟩ := sphere_cone_blowup hD hball hn hE
  refine ⟨L, ?_⟩
  let A (r : ℝ) (x : Point (D + 1)) := r⁻¹ • (v x - v p)
  let B (r : ℝ) (x : Point (D + 1)) (i j : Fin (D + 1)) :=
    fderiv ℝ ψ (r⁻¹ • (x - p)) (tangent (Ω.normal x) i j)
  let f (r : ℝ) (x : Point (D + 1)) := ∑ i, ∑ j, A r x (i, j, 0) * B r x i j
  let F (r : ℝ) (z : Point ((D + 1) - 1)) := J (r • z) * f r (γ (r • z))
  let G (z : Point ((D + 1) - 1)) := ∑ i, ∑ j,
    (L (e z) + ‖e z‖ • E (‖e z‖⁻¹ • e z)) (i, j, 0) *
      fderiv ℝ ψ (e z) (tangent p i j)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ρ := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (gt_mem_nhds hρ)] with r hr hrρ
    exact ⟨hr, hrρ⟩
  have hsup (r : ℝ) (hr : 0 < r) (x : Point (D + 1)) (hx : x ∉ Metric.ball p r) : f r x = 0 := by
    have hnot : r⁻¹ • (x - p) ∉ tsupport ψ := by
      intro h
      have hh := hK h
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        inv_mul_lt_iff₀ hr, mul_one] at hh
      exact hx (by rwa [Metric.mem_ball, dist_eq_norm])
    simp [f, B, fderiv_of_notMem_tsupport ℝ hnot]
  have hEq : (fun r => (r ^ D)⁻¹ * ∫ x, f r x ∂surface Ω) =ᶠ[𝓝[>] 0]
      (fun r => ∫ z, F r z ∂μ) := by
    filter_upwards [hsmall] with r hr
    rw [graph_integral_dilate hD hρ hr.1 hr.2.le hg (fun x _ hx => hsup r hr.1 x hx),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.1.ne'), one_mul]
  change Tendsto _ _ (𝓝 (∫ z, G z ∂μ))
  suffices hh : Tendsto (fun r => ∫ z, F r z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, G z ∂μ)) from hh.congr' hEq.symm
  have hγ : ContDiff ℝ 1 γ :=
    (contDiff_const.add e.contDiff).sub ((hg.2.2.1.of_le (by simp)).smul contDiff_const)
  have hJ : Continuous J :=
    Real.continuous_sqrt.comp (continuous_const.add
      ((hg.2.2.1.continuous_fderiv (by simp)).norm.pow 2))
  have hγ₀ : γ 0 = p := by simp [γ, hg.2.2.2.1]
  have hJ₀ : J 0 = 1 := by simp [J, hg.2.2.2.2.1]
  have hs (r : ℝ) (hr : 0 < r ∧ r < ρ) (z : Point ((D + 1) - 1)) (hz : z ∈ Metric.ball 0 1) :
      r • z ∈ Metric.ball 0 ρ := by
    have hnz : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_lt_of_lt_one_right hr.1 hnz).trans hr.2
  have hγb (r : ℝ) (hr : 0 < r ∧ r < ρ) (z : Point ((D + 1) - 1)) (hz : z ∈ Metric.ball 0 1) :
      γ (r • z) ∈ boundary Ω := by
    have hz' := hs r hr z hz
    have ht := hg.2.2.2.2.2.1 (r • z) hz'
    rw [abs_lt] at ht
    exact (graph_frontier (BdryError.domainOpen Ω) hρ hg hz'
      (show h (r • z) ∈ Ioo (-ρ) ρ from ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2 rfl
  have hlim (z : Point ((D + 1) - 1)) (hz : z ∈ Metric.ball 0 1) :
      Tendsto (fun r => F r z) (𝓝[>] 0) (𝓝 (G z)) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have htz : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using ht.smul_const z
    have hγp : Tendsto (fun r : ℝ => γ (r • z)) (𝓝[>] 0) (𝓝 p) :=
      hγ₀ ▸ (hγ.continuous.continuousAt.tendsto.comp htz)
    have hJp : Tendsto (fun r : ℝ => J (r • z)) (𝓝[>] 0) (𝓝 1) :=
      hJ₀ ▸ (hJ.continuousAt.tendsto.comp htz)
    have hB (i j : Fin (D + 1)) :
        Tendsto (fun r => B r (γ (r • z)) i j) (𝓝[>] 0)
          (𝓝 (fderiv ℝ ψ (e z) (tangent p i j))) := by
      have htangent : Tendsto (fun r : ℝ => tangent (Ω.normal (γ (r • z))) i j) (𝓝[>] 0)
          (𝓝 (tangent p i j)) := by
        have hC := (tangentGenerator i j).continuous.continuousAt.tendsto.comp hγp
        have hC' : Tendsto (fun r : ℝ => tangent (γ (r • z)) i j) (𝓝[>] 0) (𝓝 (tangent p i j)) := by
          change Tendsto (fun r : ℝ => tangentGenerator i j (γ (r • z))) (𝓝[>] 0)
            (𝓝 (tangentGenerator i j p)) at hC
          simpa only [tangentGenerator_apply] using hC
        apply hC'.congr'
        filter_upwards [hsmall] with r hr
        rw [hnormal _ (hγb r hr z hz)]
      have hRay : Tendsto (fun r : ℝ => r⁻¹ • (γ (r • z) - p)) (𝓝[>] 0) (𝓝 (e z)) :=
        chart_ray_limit (p := p) (e := e) (hg.2.2.1.of_le (by simp)) hg.2.2.2.1 hg.2.2.2.2.1 z
      have hPair := ((hψ.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hRay).prodMk_nhds htangent
      exact (isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp hPair)
    have hA : Tendsto (fun r => A r (γ (r • z))) (𝓝[>] 0)
        (𝓝 (L (e z) + ‖e z‖ • E (‖e z‖⁻¹ • e z))) := by
      by_cases hz₀ : z = 0
      · subst z
        simp [A, hγ₀]
      have hno : inner ℝ p (e z) = 0 := by
        have hh : e z ∈ (LinearMap.range e.toLinearMap : Set (Point (D + 1))) :=
          LinearMap.mem_range_self e.toLinearMap z
        rw [hg.2.1, mem_ofPred_eq] at hh
        exact (real_inner_comm (e z) p).trans hh
      have he₀ : e z ≠ 0 := fun hz' => hz₀ (e.injective (hz'.trans e.map_zero.symm))
      apply (hL (e z) hno he₀).congr'
      filter_upwards [hsmall] with r hr
      have hγ' := sphere_graph_shape hD hball hp hρ hρ₁ (by simpa only [hnormal _ hp] using hg) (hs r hr z hz)
      change p + e (r • z) - h (r • z) • Ω.normal p =
        √(1 - ‖r • z‖ ^ 2) • p + e (r • z) at hγ'
      rw [hnormal _ hp] at hγ'
      have hshape : γ (r • z) = nearPoint p (‖e z‖⁻¹ • e z) (r * ‖e z‖) := by
        change p + e (r • z) - h (r • z) • p = _
        rw [hγ', nearPoint, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, e.norm_map,
          map_smul, mul_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hz₀)]
      simp only [A, hshape]
      rfl
    have hsum : Tendsto (fun r => f r (γ (r • z))) (𝓝[>] 0) (𝓝 (G z)) :=
      tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) (i, j, (0 : Fin 1))).continuous.continuousAt.tendsto.comp hA).mul (hB i j))))
    have hm := hJp.mul hsum
    simpa only [F, one_mul] using hm
  have hc (r : ℝ) (hr : 0 < r ∧ r < ρ) : ContinuousOn (F r) (Metric.ball 0 1) := by
    have hscale : Continuous (fun z : Point ((D + 1) - 1) => r • z) := continuous_const_smul r
    have hγr : Continuous (fun z => γ (r • z)) := hγ.continuous.comp hscale
    have hdγ : MapsTo (fun z => γ (r • z)) (Metric.ball 0 1) (boundary Ω) := fun z hz => hγb r hr z hz
    have hn' : ContinuousOn (fun z => Ω.normal (γ (r • z))) (Metric.ball 0 1) :=
      hγr.continuousOn.congr (fun _ hz => hnormal _ (hdγ hz))
    have hA : ContinuousOn (fun z => A r (γ (r • z))) (Metric.ball 0 1) := by
      have h := (continuousOn_const (c := r⁻¹)).smul
        ((hv.continuousOn.comp hγr.continuousOn hdγ).sub (continuousOn_const (c := v p)))
      exact h
    have hB (i j : Fin (D + 1)) : ContinuousOn (fun z => B r (γ (r • z)) i j) (Metric.ball 0 1) := by
      have h1 : Continuous (fun z => fderiv ℝ ψ (r⁻¹ • (γ (r • z) - p))) :=
        (hψ.continuous_fderiv one_ne_zero).comp
          ((continuous_const (y := r⁻¹)).smul (hγr.sub (continuous_const (y := p))))
      have h2' := (tangentGenerator i j).continuous.comp_continuousOn hn'
      have h2 : ContinuousOn (fun z => tangent (Ω.normal (γ (r • z))) i j) (Metric.ball 0 1) := by
        change ContinuousOn (fun z => tangentGenerator i j (Ω.normal (γ (r • z)))) _ at h2'
        simpa only [tangentGenerator_apply] using h2'
      exact h1.continuousOn.clm_apply h2
    refine (hJ.comp hscale).continuousOn.mul ?_
    exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j, (0 : Fin 1))).continuous.comp_continuousOn hA).mul (hB i j))
  have hcompact : IsCompact (Metric.closedBall (0 : Point ((D + 1) - 1)) ρ) := isCompact_closedBall _ _
  obtain ⟨Cγ, hCγ⟩ := hcompact.bddAbove_image (hγ.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨CJ, hCJ⟩ := hcompact.bddAbove_image hJ.norm.continuousOn
  have hKc : IsCompact (tsupport ψ) :=
    (isCompact_closedBall (0 : Point (D + 1)) 1).of_isClosed_subset (isClosed_tsupport ψ)
      (hK.trans Metric.ball_subset_closedBall)
  obtain ⟨Cψ, hCψ⟩ := hKc.bddAbove_image (hψ.continuous_fderiv one_ne_zero).norm.continuousOn
  have hψB (x : Point (D + 1)) : ‖fderiv ℝ ψ x‖ ≤ max Cψ 0 := by
    by_cases hx : x ∈ tsupport ψ
    · exact (hCψ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact le_max_right _ _
  let CB : ℝ := ∑ i : Fin (D + 1), ∑ j : Fin (D + 1), ‖tangentGenerator i j‖
  let M := max CJ 0 * ((C : ℝ) * max Cγ 0 * max Cψ 0 * CB)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (measure_ball_lt_top : volume (Metric.ball (0 : Point ((D + 1) - 1)) 1) < ⊤).ne
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (hsmall.mono fun r hr => (hc r hr).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    (hsmall.mono fun r hr => ?_) (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with z hz
    have hz' : r • z ∈ Metric.closedBall 0 ρ := Metric.ball_subset_closedBall (hs r hr z hz)
    have hγB : ‖γ (r • z) - p‖ ≤ max Cγ 0 * r := by
      have h : ‖γ (r • z) - γ 0‖ ≤ max Cγ 0 * ‖r • z - 0‖ :=
        (convex_closedBall (0 : Point ((D + 1) - 1)) ρ).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hγ.differentiable one_ne_zero x) (fun x hx => (hCγ (mem_image_of_mem _ hx)).trans (le_max_left _ _))
        (Metric.mem_closedBall_self hρ.le) hz'
      rw [hγ₀, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1] at h
      exact h.trans (by
        have hz₁ : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
        gcongr
        exact mul_le_of_le_one_right hr.1.le hz₁.le)
    have hAB : ‖A r (γ (r • z))‖ ≤ (C : ℝ) * max Cγ 0 := by
      have hV := hv.dist_le_mul _ (hγb r hr z hz) _ hp
      rw [dist_eq_norm, dist_eq_norm] at hV
      rw [show A r (γ (r • z)) = r⁻¹ • (v (γ (r • z)) - v p) from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr.1)]
      calc
        _ ≤ r⁻¹ * (C * (max Cγ 0 * r)) :=
          mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hγB C.coe_nonneg)) (inv_nonneg.mpr hr.1.le)
        _ = _ := by field_simp [hr.1.ne']
    have hBB (i j : Fin (D + 1)) :
        ‖B r (γ (r • z)) i j‖ ≤ max Cψ 0 * ‖tangentGenerator i j‖ := by
      have hγnorm : ‖γ (r • z)‖ = 1 := by
        simpa only [hb, Metric.mem_sphere, dist_zero_right] using hγb r hr z hz
      dsimp only [B]
      rw [hnormal _ (hγb r hr z hz),
        ← tangentGenerator_apply]
      apply ((fderiv ℝ ψ _).le_opNorm _).trans
      exact mul_le_mul (hψB _) (by
        have ht := (tangentGenerator i j).le_opNorm (γ (r • z))
        simpa only [hγnorm, mul_one] using ht) (norm_nonneg _) (le_max_right _ _)
    rw [show F r z = J (r • z) * _ from rfl, norm_mul]
    have hFB : ‖f r (γ (r • z))‖ ≤ (C : ℝ) * max Cγ 0 * max Cψ 0 * CB := by
      unfold f CB
      refine (norm_sum_le _ _).trans ?_
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul ((PiLp.norm_apply_le _ _).trans hAB) (hBB i j) (norm_nonneg _) (by positivity)
    exact mul_le_mul ((hCJ (mem_image_of_mem _ hz')).trans (le_max_left _ _))
      hFB (norm_nonneg _) (by positivity)
  · exact (ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet).mono fun z hz => hlim z hz

end BoundaryLayers.DenseKinks
