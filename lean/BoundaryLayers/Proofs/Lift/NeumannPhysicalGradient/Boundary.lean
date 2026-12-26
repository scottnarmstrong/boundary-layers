/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Helpers
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphFTC
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.Geometry.Euclidean.Volume.Measure

/-! Tangential integration by parts on an affine half-space face.
SZ16 L773–778, SZ17 L1330–1368, PROOF §7.2. -/

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannGradient

variable {d m : ℕ}

public theorem faceEq (n : Point d) (a : ℝ) (hn : ‖n‖ = 1) :
    frontier (halfSpace n a) = {x | inner ℝ x n = a} := by
  refine subset_antisymm (frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro q hq
  change inner ℝ q n = a at hq
  have hD : IsOpen (halfSpace n a) := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  rw [frontier, hD.interior_eq]
  refine ⟨Metric.mem_closure_iff.2 ?_, fun h : inner ℝ q n < a => hq.not_lt h⟩
  intro ε hε
  refine ⟨q - (ε / 2) • n, ?_, ?_⟩
  · change inner ℝ (q - (ε / 2) • n) n < a
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, hq]
    linarith
  · rw [dist_eq_norm, show q - (q - (ε / 2) • n) = (ε / 2) • n by abel,
      norm_smul, Real.norm_of_nonneg (by positivity), hn, mul_one]
    linarith

public theorem faceFrame (hd : 2 ≤ d) (n : Point d) (a : ℝ) (hn : ‖n‖ = 1) :
    ∃ (q : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d),
      LinearMap.range E.toLinearMap = {x | inner ℝ x n = 0} ∧
      Set.range (fun z => q + E z) = frontier (halfSpace n a) := by
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  obtain ⟨ρ, M, _, _, _, hc⟩ := DomainClassCharts.proof Ω hd
  let q := a • n
  have hq : inner ℝ q n = a := by
    simp [q, real_inner_smul_left, hn]
  have hqf : q ∈ frontier (halfSpace n a) := by rw [faceEq n a hn]; exact hq
  obtain ⟨E, h, hg, _⟩ := hc (halfSpace n a) (fun _ => n)
    (Or.inr (Or.inl ⟨n, hn, a, rfl, fun _ _ => rfl⟩)) q hqf
  have hE := hg.2.1
  refine ⟨q, E, hE, ?_⟩
  rw [faceEq n a hn]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
    have hz' : inner ℝ (E z) n = 0 := by
      change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hz
      rwa [hE] at hz
    change inner ℝ (q + E z) n = a
    rw [inner_add_left, hq, hz', add_zero]
  · intro hx
    have hx' : x - q ∈ LinearMap.range E.toLinearMap := by
      change x - q ∈ (LinearMap.range E.toLinearMap : Set (Point d))
      rw [hE]
      change inner ℝ (x - q) n = 0
      rw [inner_sub_left, show inner ℝ x n = a from hx, hq, sub_self]
    obtain ⟨z, hz⟩ := hx'
    exact ⟨z, by change q + E z = x; rw [show E z = x - q from hz]; abel⟩

private theorem integralDirection {k : ℕ} {F : Point k → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (z : Point k) :
    (∫ x, fderiv ℝ F x z) = 0 := by
  have hsum (x : Point k) :
      fderiv ℝ F x z = ∑ i, fderiv ℝ F x
        ((EuclideanSpace.basisFun (Fin k) ℝ).repr z i •
          EuclideanSpace.basisFun (Fin k) ℝ i) := by
    rw [← map_sum, OrthonormalBasis.sum_repr]
  simp_rw [hsum]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    simp only [map_smul]
    rw [integral_smul, EuclideanSpace.basisFun_apply]
    have hi := integral_coordinate_derivative hF hFc i
    unfold basis at hi
    rw [hi, smul_zero]
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hFc.fderiv_apply ℝ _)

/-- A compact smooth scalar on the face has zero integral of each constant
tangential derivative. -/
public theorem integralFaceDirection (hd : 2 ≤ d) (n T : Point d) (a : ℝ)
    (hn : ‖n‖ = 1) (hT : inner ℝ T n = 0)
    (F : Point d → ℝ) (hF : SmoothNear (frontier (halfSpace n a)) F)
    (hFc : HasCompactSupport F) :
    (∫ x, fderiv ℝ F x T ∂domainSurface (halfSpace n a)) = 0 := by
  obtain ⟨q, E, hE, he⟩ := faceFrame hd n a hn
  let e : Point (d - 1) → Point d := fun z => q + E z
  have hei : Isometry e := (isometry_add_left q).comp E.isometry
  have hμ : MeasurePreserving e volume (domainSurface (halfSpace n a)) := by
    refine ⟨hei.continuous.measurable, ?_⟩
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1),
      hei.map_euclideanHausdorffMeasure, domainSurface, he]
  obtain ⟨z, hz⟩ : T ∈ LinearMap.range E.toLinearMap := by
    change T ∈ (LinearMap.range E.toLinearMap : Set (Point d))
    rw [hE]
    exact hT
  obtain ⟨U, hU, hsub, hFU⟩ := hF
  have heU : ∀ y, e y ∈ U := fun y => hsub (he ▸ mem_range_self y)
  have hEs : ContDiff ℝ ∞ e := (contDiff_const : ContDiff ℝ ∞ (fun _ : Point (d - 1) => q)).add E.toContinuousLinearMap.contDiff
  have hs : ContDiff ℝ ∞ (F ∘ e) := contDiff_iff_contDiffAt.2 fun y =>
    (hFU.contDiffAt (hU.mem_nhds (heU y))).comp y hEs.contDiffAt
  have hc := hFc.comp_isClosedEmbedding hei.isClosedEmbedding
  rw [← hμ.integral_comp hei.isClosedEmbedding.measurableEmbedding]
  have hder (y : Point (d - 1)) : fderiv ℝ (F ∘ e) y z = fderiv ℝ F (e y) T := by
    have hdy : HasFDerivAt e E.toContinuousLinearMap y :=
      E.toContinuousLinearMap.hasFDerivAt.const_add q
    rw [((hFU.contDiffAt (hU.mem_nhds (heU y))).differentiableAt (by simp)).hasFDerivAt.comp y hdy |>.fderiv]
    change fderiv ℝ F (e y) (E z) = _
    rw [show E z = T from hz]
  change (∫ y, fderiv ℝ F (e y) T) = 0
  simp_rw [← hder]
  exact integralDirection (hs.of_le (by simp)) hc z

/-- Continuity on the flat face and compact support suffice for surface integrability. -/
public theorem faceIntegrable (hd : 2 ≤ d) (n : Point d) (a : ℝ) (hn : ‖n‖ = 1)
    {f : Point d → ℝ} (hf : ContinuousOn f (frontier (halfSpace n a)))
    (hc : HasCompactSupport f) : Integrable f (domainSurface (halfSpace n a)) := by
  obtain ⟨q, E, _, he⟩ := faceFrame hd n a hn
  let e : Point (d - 1) → Point d := fun z => q + E z
  have hei : Isometry e := (isometry_add_left q).comp E.isometry
  have hμ : MeasurePreserving e volume (domainSurface (halfSpace n a)) := by
    refine ⟨hei.continuous.measurable, ?_⟩
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1),
      hei.map_euclideanHausdorffMeasure, domainSurface, he]
  apply (hμ.integrable_comp_emb hei.isClosedEmbedding.measurableEmbedding).1
  have hcont : Continuous (f ∘ e) :=
    continuousOn_univ.1 (hf.comp hei.continuous.continuousOn (fun y _ => he ▸ mem_range_self y))
  exact hcont.integrable_of_hasCompactSupport (hc.comp_isClosedEmbedding hei.isClosedEmbedding)

public theorem facePair (hd : 2 ≤ d) (n T : Point d) (a : ℝ)
    (hn : ‖n‖ = 1) (hT : inner ℝ T n = 0)
    (f w : Field d m) (hf : ContDiff ℝ ∞ f)
    (hw : SmoothNear (frontier (halfSpace n a)) w) (hwc : HasCompactSupport w) :
    let μ := domainSurface (halfSpace n a)
    let F := fun x => inner ℝ (fderiv ℝ f x T) (w x)
    let G := fun x => inner ℝ (f x) (fderiv ℝ w x T)
    Integrable F μ ∧ Integrable G μ ∧ (∫ x, F x ∂μ) = -(∫ x, G x ∂μ) := by
  intro μ F G
  obtain ⟨U, hU, hs, hwU⟩ := hw
  have hF : Integrable F μ := faceIntegrable hd n a hn
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.inner
      (hwU.continuousOn.mono hs)) (hwc.mono fun x hx => by
        contrapose! hx
        simp only [Function.mem_support, not_not] at hx ⊢
        change inner ℝ (fderiv ℝ f x T) (w x) = 0
        rw [show w x = 0 from hx, inner_zero_right])
  have hG : Integrable G μ := faceIntegrable hd n a hn
    (hf.continuous.continuousOn.inner
      (((hwU.fderiv_of_isOpen hU (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiffOn_const).continuousOn.mono hs)) ((hwc.fderiv_apply ℝ T).mono fun x hx => by
          contrapose! hx
          simp only [Function.mem_support, not_not] at hx ⊢
          change inner ℝ (f x) (fderiv ℝ w x T) = 0
          rw [show fderiv ℝ w x T = 0 from hx, inner_zero_right])
  let h := fun x => inner ℝ (f x) (w x)
  have hh : SmoothNear (frontier (halfSpace n a)) h :=
    ⟨U, hU, hs, hf.contDiffOn.inner ℝ hwU⟩
  have hhc : HasCompactSupport h := hwc.mono fun x hx => by
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    change inner ℝ (f x) (w x) = 0
    rw [show w x = 0 from hx, inner_zero_right]
  have hzero := integralFaceDirection hd n T a hn hT h hh hhc
  have heq : (fun x => fderiv ℝ h x T) =ᵐ[μ] fun x => F x + G x := by
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier (s := halfSpace n a)).measurableSet] with x hx
    exact (fderiv_inner_apply ℝ (hf.differentiable (by simp) x)
      ((hwU.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt (by simp)) T).trans (add_comm _ _)
  change (∫ x, fderiv ℝ h x T ∂μ) = 0 at hzero
  rw [integral_congr_ae heq, integral_add hF hG] at hzero
  exact ⟨hF, hG, by linarith⟩

end BoundaryLayers.NeumannGradient
