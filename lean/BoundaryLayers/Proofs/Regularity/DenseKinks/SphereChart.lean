/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereConeBlowup
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import all BoundaryLayers.Proofs.Found.SurfaceGraphArea.SurfaceArea
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere

/-! The graph coordinates for the sphere in the weak blow-up. -/

open Filter Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {D : ℕ} {Ω : Domain (D + 1)}

/-- In the graph-coordinate chart, a sphere point has the positive normal
coordinate specified by the rational cone expansion. -/
public theorem sphere_graph_shape (hD : 1 ≤ D) (hball : Ω.interior = Metric.ball 0 1)
    {p : Point (D + 1)} (hp : p ∈ boundary Ω) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {e : Point ((D + 1) - 1) →ₗᵢ[ℝ] Point (D + 1)}
    {h : Point ((D + 1) - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ e h)
    {z : Point ((D + 1) - 1)} (hz : z ∈ Metric.ball 0 ρ) :
    p + e z - h z • Ω.normal p = √(1 - ‖z‖ ^ 2) • p + e z := by
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨hb, hn⟩ := KinkBallNormal.proof Ω hd hball
  have hpn : ‖p‖ = 1 := by simpa only [hb, Metric.mem_sphere, dist_zero_right] using hp
  have ht := hg.2.2.2.2.2.1 z hz
  have hth : h z ∈ Ioo (-ρ) ρ := by
    rw [abs_lt] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : p + e z - h z • Ω.normal p ∈ boundary Ω :=
    (graph_frontier (BdryError.domainOpen Ω) hρ hg hz hth).2 rfl
  have hz' : ‖p + e z - h z • Ω.normal p‖ = 1 := by
    simpa only [hb, Metric.mem_sphere, dist_zero_right] using hmem
  have ho : inner ℝ (e z) p = 0 := by
    have h : e z ∈ (LinearMap.range e.toLinearMap : Set (Point (D + 1))) :=
      LinearMap.mem_range_self e.toLinearMap z
    rwa [hg.2.1, mem_ofPred_eq, hn p hp] at h
  have hx : p + e z - h z • Ω.normal p = (1 - h z) • p + e z := by
    rw [hn p hp, sub_smul, one_smul, sub_add_eq_add_sub]
  have hpos : 0 < 1 - h z := by
    have := le_abs_self (h z)
    linarith
  have horth : inner ℝ ((1 - h z) • p) (e z) = 0 := by
    rw [real_inner_smul_left, real_inner_comm (e z) p, ho, mul_zero]
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [← hx, hz', norm_smul, hpn, mul_one, Real.norm_eq_abs, abs_of_pos hpos, e.norm_map] at hs
  have hsq : (1 - h z) ^ 2 = 1 - ‖z‖ ^ 2 := by nlinarith
  rw [hx, ← hsq, Real.sqrt_sq hpos.le]

/-- Surface integrals supported in a shrinking ball pull back to one fixed
coordinate ball with the graph area density. -/
public theorem graph_integral_dilate {p ν : Point (D + 1)} {ρ r : ℝ}
    (hD : 1 ≤ D) (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    {e : Point ((D + 1) - 1) →ₗᵢ[ℝ] Point (D + 1)}
    {h : Point ((D + 1) - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior p ν ρ e h)
    {f : Point (D + 1) → ℝ} (hf : ∀ x ∈ boundary Ω, x ∉ Metric.ball p r → f x = 0) :
    (∫ x, f x ∂surface Ω) = r ^ D *
      ∫ z in Metric.ball 0 1, √(1 + ‖fderiv ℝ h (r • z)‖ ^ 2) *
        f (p + e (r • z) - h (r • z) • ν) := by
  let γ := fun z => p + e z - h z • ν
  let U := Metric.ball (0 : Point ((D + 1) - 1)) ρ
  let J := fun z => √(1 + ‖fderiv ℝ h z‖ ^ 2)
  let A := inwardChart p ν e hg.1 hg.2.1
  have hγ (z : Point ((D + 1) - 1)) : γ z = A (z, h z) :=
    (inwardChart_apply _ _ _ _ _ _ _).symm
  have hclosed : IsClosed {q : Point ((D + 1) - 1) × ℝ | q.2 = h q.1} :=
    isClosed_eq continuous_snd (hg.2.2.1.continuous.comp continuous_fst)
  have hemb : Topology.IsClosedEmbedding γ := by
    have H : Topology.IsClosedEmbedding (fun z => (z, h z)) := by
      refine ⟨Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl)
        continuous_fst (continuous_id.prodMk hg.2.2.1.continuous), ?_⟩
      convert hclosed using 1
      ext q
      exact ⟨by rintro ⟨z, rfl⟩; rfl, fun hq => ⟨q.1, Prod.ext rfl hq.symm⟩⟩
    exact (show γ = A ∘ (fun z => (z, h z)) from funext hγ) ▸ A.isClosedEmbedding.comp H
  have harea : Measure.map γ ((volume.restrict U).withDensity
      (fun z => ENNReal.ofReal (J z))) = (surface Ω).restrict (γ '' U) :=
    GraphSurfaceArea.proof Ω.interior p ν ρ e h (by omega) hρ hg
  have hRestrict : (∫ x, f x ∂surface Ω) = ∫ x in γ '' U, f x ∂surface Ω := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    filter_upwards [BdryError.boundaryAE Ω] with x hx hnot
    apply hf x hx
    intro hxB
    have hh := frontier_ball_subset_graph hg hrρ ⟨hxB, hx⟩
    exact hnot.2 ((image_mono (Metric.ball_subset_ball hrρ)) hh)
  have hJ : Continuous J :=
    Real.continuous_sqrt.comp (continuous_const.add
      ((hg.2.2.1.continuous_fderiv (by simp)).norm.pow 2))
  rw [hRestrict, ← harea, hemb.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hJ.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hJ₀ (z : Point ((D + 1) - 1)) : 0 ≤ J z := Real.sqrt_nonneg _
  simp only [ENNReal.toReal_ofReal (hJ₀ _), smul_eq_mul]
  let F := Set.indicator U (fun z => J z * f (γ z))
  have hin (z : Point ((D + 1) - 1)) (hz : z ∉ Metric.ball 0 1) : F (r • z) = 0 := by
    by_cases hz' : r • z ∈ U
    · change U.indicator (fun z => J z * f (γ z)) (r • z) = 0
      rw [indicator_of_mem hz']
      have hperp : inner ℝ (e (r • z)) ν = 0 := by
        have hh : e (r • z) ∈ (LinearMap.range e.toLinearMap : Set (Point (D + 1))) :=
          LinearMap.mem_range_self e.toLinearMap _
        rwa [hg.2.1, mem_ofPred_eq] at hh
      have ht := hg.2.2.2.2.2.1 (r • z) hz'
      have hγb : γ (r • z) ∈ boundary Ω :=
        (graph_frontier (BdryError.domainOpen Ω) hρ hg hz' (by
          rw [abs_lt] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2 rfl
      rw [hf _ hγb, mul_zero]
      rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have hz₁ : 1 ≤ ‖z‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hsq : ‖γ (r • z) - p‖ ^ 2 = ‖r • z‖ ^ 2 + h (r • z) ^ 2 := by
        change ‖p + e (r • z) - h (r • z) • ν - p‖ ^ 2 = _
        rw [show p + e (r • z) - h (r • z) • ν - p = e (r • z) + (-h (r • z)) • ν by
          rw [neg_smul]; abel]
        have ho : inner ℝ (e (r • z)) ((-h (r • z)) • ν) = 0 := by
          rw [real_inner_smul_right, hperp, mul_zero]
        have ht := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
        have hm : ‖(-h (r • z)) • ν‖ = |h (r • z)| := by simp [norm_smul, hg.1, Real.norm_eq_abs]
        simp only [e.norm_map, hm] at ht
        simpa only [← pow_two, sq_abs] using ht
      have hs : ‖r • z‖ ≤ ‖γ (r • z) - p‖ := by
        have hh : ‖r • z‖ ^ 2 ≤ ‖γ (r • z) - p‖ ^ 2 := by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hs
      exact (le_mul_of_one_le_right hr.le hz₁).trans hs
    · exact indicator_of_notMem hz' _
  have hon (z : Point ((D + 1) - 1)) (hz : z ∈ Metric.ball 0 1) :
      F (r • z) = J (r • z) * f (γ (r • z)) := by
    apply indicator_of_mem
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hz₁ : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
    exact (mul_lt_of_lt_one_right hr hz₁).trans_le hrρ
  have hscale := Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le)
  have hdim : Module.finrank ℝ (Point ((D + 1) - 1)) = D := by simp
  rw [hdim, smul_eq_mul, integral_indicator Metric.isOpen_ball.measurableSet] at hscale
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hin,
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet hon] at hscale
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

end BoundaryLayers.DenseKinks
