/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Surface
public import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphFTC
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Local divergence identity in the inward chart. SLN L13641–13665. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers

private theorem setIntegral_eq_of_local_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {S T V : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : S ∩ V = T ∩ V) (hf : ∀ x ∉ V, f x = 0) :
    (∫ x in S, f x ∂μ) = ∫ x in T, f x ∂μ := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
        (show S ∩ V ⊆ S from inter_subset_left) (fun x hx => hf x (fun hv => hx.2 ⟨hx.1, hv⟩)),
    hST]
  symm
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT inter_subset_left
    (fun x hx => hf x (fun hv => hx.2 ⟨hx.1, hv⟩))

/-- Compact fields in a graph cylinder have the boundary flux from the outward unit normal. -/
public theorem chart_directional_integral {d : ℕ} (harea : GraphSurfaceArea.Stmt)
    {D : Set (Point d)} {n : Point d → Point d} {p ν : Point d} {ρ : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hd : 2 ≤ d) (hD : IsOpen D) (hρ : 0 < ρ) (hg : BoundaryGraph D p ν ρ E h)
    (hs : ∀ q ∈ frontier D, ‖n q‖ = 1 ∧ D ⊆ halfSpace (n q) (inner ℝ q (n q)))
    {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (hK : tsupport f ⊆ (inwardChart p ν E hg.1 hg.2.1) ''
      (Metric.ball 0 ρ ×ˢ Ioo (-ρ) ρ))
    (b : Point d) :
    (∫ x in D, fderiv ℝ f x b) = ∫ x, inner ℝ b (n x) * f x ∂domainSurface D := by
  let e := inwardChart p ν E hg.1 hg.2.1
  let B := Metric.ball (0 : Point (d - 1)) ρ ×ˢ Ioo (-ρ) ρ
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let A := {q : Point (d - 1) × ℝ | h q.1 < q.2}
  let γ := fun z => p + E z - h z • ν
  let j := fun z => Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2)
  let m := domainSurface D
  let k := fun x => inner ℝ b (n x) * f x
  have hh : ContDiff ℝ ∞ h := hg.2.2.1
  have hcut : e ⁻¹' D ∩ B = A ∩ B := by
    ext q
    change (e q ∈ D ∧ q ∈ B) ↔ (h q.1 < q.2 ∧ q ∈ B)
    rw [and_congr_left_iff]
    intro hq
    rw [show e q = p + E q.1 - q.2 • ν from inwardChart_apply _ _ _ _ _ _ _]
    exact hg.2.2.2.2.2.2 q.1 hq.1 q.2 hq.2
  let w := (e.symm (p + b)).1
  let v := (e.symm (p + b)).2
  have wb : E w - v • ν = b := by
    have he := e.apply_symm_apply (p + b)
    rw [show e (e.symm (p + b)) = p + (E w - v • ν) by
      rw [← add_sub_assoc]
      exact inwardChart_apply _ _ _ _ _ _ _] at he
    exact add_left_cancel he
  let L : (Point (d - 1) × ℝ) →L[ℝ] Point d :=
    E.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) -
      (ContinuousLinearMap.snd ℝ _ _).smulRight ν
  have hL : e = fun q => p + L q := by
    funext q
    rw [show e q = p + E q.1 - q.2 • ν from inwardChart_apply _ _ _ _ _ _ _]
    exact add_sub_assoc _ _ _
  have heC : ContDiff ℝ 1 e := by rw [hL]; exact contDiff_const.add L.contDiff
  let F := f ∘ e
  have hFC : ContDiff ℝ 1 F := hf.comp heC
  have hFK : HasCompactSupport F := hk.comp_isClosedEmbedding e.isClosedEmbedding
  have hfder (q : Point (d - 1) × ℝ) :
      fderiv ℝ F q (w, v) = fderiv ℝ f (e q) b := by
    have he' : HasFDerivAt e L q := hL ▸ L.hasFDerivAt.const_add p
    rw [((hf.differentiable one_ne_zero _).hasFDerivAt.comp q he').fderiv]
    exact congrArg (fderiv ℝ f (e q)) wb
  have hem := (inwardChart_measure p ν E hg.1 hg.2.1).restrict_preimage hD.measurableSet
  have hbulk :
      (∫ x in D, fderiv ℝ f x b) = ∫ z, (fderiv ℝ h z w - v) * f (γ z) := by
    rw [← hem.integral_comp e.measurableEmbedding]
    change (∫ q in e ⁻¹' D, fderiv ℝ f (e q) b) = _
    simp_rw [← hfder]
    rw [setIntegral_eq_of_local_eq (e.continuous.measurable hD.measurableSet)
      (isOpen_lt (hh.continuous.comp continuous_fst) continuous_snd).measurableSet hcut]
    · rw [show (fun z => (fderiv ℝ h z w - v) * f (γ z)) =
          (fun z => (fderiv ℝ h z w - v) * F (z, h z)) from funext fun z => by
          rw [show γ z = e (z, h z) from (inwardChart_apply _ _ _ _ _ _ _).symm]
          rfl]
      exact integral_graph_directional hFC hFK hh w v
    · intro q hq
      rw [hfder, fderiv_of_notMem_tsupport ℝ fun hx =>
        hq ((e.injective.mem_set_image).1 (hK hx)), zero_apply]
  have hγ (z : Point (d - 1)) : γ z = e (z, h z) := (inwardChart_apply _ _ _ _ _ _ _).symm
  have hC : IsClosed {q : Point (d - 1) × ℝ | q.2 = h q.1} :=
    isClosed_eq continuous_snd (hh.continuous.comp continuous_fst)
  have hγemb : MeasurableEmbedding γ := by
    have H : Topology.IsClosedEmbedding (fun z : Point (d - 1) => (z, h z)) := by
      refine ⟨Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl)
        continuous_fst (continuous_id.prodMk hh.continuous), ?_⟩
      convert hC using 1
      ext q
      exact ⟨by rintro ⟨z, rfl⟩; rfl, fun hq => ⟨q.1, Prod.ext rfl hq.symm⟩⟩
    exact (show γ = e ∘ (fun z => (z, h z)) from funext hγ) ▸
      e.measurableEmbedding.comp H.measurableEmbedding
  have hmeet : frontier D ∩ e '' B ⊆ γ '' U := by
    rintro x ⟨hx, q, hq, rfl⟩
    have hfront : p + E q.1 - q.2 • ν ∈ frontier D := by
      rwa [← inwardChart_apply p ν E hg.1 hg.2.1 q.1 q.2]
    have ht := (graph_frontier hD hρ hg hq.1 hq.2).1 hfront
    exact ⟨q.1, hq.1, by rw [hγ, ← ht]⟩
  have hrestrict : (∫ x, k x ∂m) = ∫ x in γ '' U, k x ∂m := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (s := frontier D) isClosed_frontier.measurableSet] with x hx hnot
    change inner ℝ b (n x) * f x = 0
    apply mul_eq_zero_of_right
    by_contra hn
    exact hnot.2 (hmeet ⟨hx, hK (subset_tsupport _ hn)⟩)
  have harea' : Measure.map γ ((volume.restrict U).withDensity
      (fun z => ENNReal.ofReal (j z))) = m.restrict (γ '' U) :=
    harea D p ν ρ E h hd hρ hg
  rw [hbulk, hrestrict, ← harea', hγemb.integral_map]
  have hj : Continuous j :=
    Real.continuous_sqrt.comp (continuous_const.add ((hh.continuous_fderiv (by simp)).norm.pow 2))
  rw [integral_withDensity_eq_integral_toReal_smul hj.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  trans ∫ z in U, (fderiv ℝ h z w - v) * f (γ z)
  · rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    intro z hz
    apply mul_eq_zero_of_right
    by_contra hn
    have hB := (e.injective.mem_set_image).1 (hγ z ▸ hK (subset_tsupport _ hn))
    exact hz.2 hB.1
  · apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro z hz
    change _ = (ENNReal.ofReal (j z)).toReal * (inner ℝ b (n (γ z)) * f (γ z))
    rw [ENNReal.toReal_ofReal (show 0 ≤ j z from Real.sqrt_nonneg _), ← mul_assoc, ← wb]
    exact congrArg (fun a : ℝ => a * f (γ z)) (graph_normal hD hρ hg hs hz w v).symm
 
end BoundaryLayers
