/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Differentiation of the averages in the local form of the cone series. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.LocalForm

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [ProperSpace E] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P] [CompleteSpace F] in
private theorem joint_partial_jet {U : Set E} {V : Set P} (hU : IsOpen U) (hV : IsOpen V)
    {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) (j : ℕ) :
    ContinuousOn (fun z : E × P => iteratedFDeriv ℝ j (fun x => f (x, z.2)) z.1) (U ×ˢ V) := by
  let L := ContinuousLinearMap.inl ℝ E P
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin j => L)
  have hjet : ContinuousOn (iteratedFDeriv ℝ j f) (U ×ˢ V) :=
    ContinuousOn.continuousOn_iteratedFDeriv hf (hU.prod hV) (by simp)
  refine (A.continuous.comp_continuousOn hjet).congr ?_
  intro z hz
  let shift : E × P → E × P := fun w => w + (0, z.2)
  let W := shift ⁻¹' (U ×ˢ V)
  have hW : IsOpen W := (hU.prod hV).preimage (by fun_prop)
  have hshift : ContDiffOn ℝ ∞ (f ∘ shift) W :=
    hf.comp (by dsimp [shift]; fun_prop) (mapsTo_preimage _ _)
  have hz' : L z.1 ∈ W := by simpa [W, shift, L] using hz
  have hpre : IsOpen (L ⁻¹' W) := hW.preimage L.continuous
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  change iteratedFDeriv ℝ j (fun x => f (x, z.2)) z.1 = A (iteratedFDeriv ℝ j f z)
  have he : (fun x => f (x, z.2)) = (f ∘ shift) ∘ L := by funext x; simp [shift, L]
  rw [he]
  rw [← iteratedFDerivWithin_of_isOpen j hpre hz',
    L.iteratedFDerivWithin_comp_right hshift hW.uniqueDiffOn hpre.uniqueDiffOn hz' hj,
    iteratedFDerivWithin_of_isOpen j hW hz']
  rw [show f ∘ shift = (fun w => f (w + (0, z.2))) from rfl, iteratedFDeriv_comp_add_right]
  simp [A, L]

omit [NormedSpace ℝ P] [SecondCountableTopology P] [CompleteSpace F] in
private theorem hasFDerivAt_average {U : Set E} (hU : IsOpen U)
    {S : Set P} (hS : IsCompact S) {μ : Measure P} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ S) {g : E → P → F} {g' : E → P → E →L[ℝ] F}
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ S))
    (hg' : ContinuousOn (Function.uncurry g') (U ×ˢ S))
    (hd : ∀ y ∈ U, ∀ t ∈ S, HasFDerivAt (g · t) (g' y t) y)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, g y t ∂μ) (∫ t, g' x t ∂μ) x := by
  have hm : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hμ
  have hgi {y : E} (hy : y ∈ U) : Integrable (g y) μ := by
    rw [← hm]
    exact (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hy, ht⟩)).integrableOn_compact hS
  have hg'i : Integrable (g' x) μ := by
    rw [← hm]
    exact (hg'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, ht⟩)).integrableOn_compact hS
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let T := Metric.closedBall x (ε / 2)
  have hTU : T ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hεU
  have hTx : T ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by positivity)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x (ε / 2)).prod hS).bddAbove_image
    (hg'.norm.mono (prod_mono hTU (Subset.refl S)))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := g) (F' := g')
    (bound := fun _ => M) hTx
  · filter_upwards [hU.mem_nhds hx] with y hy using (hgi hy).aestronglyMeasurable
  · exact hgi hx
  · exact hg'i.aestronglyMeasurable
  · filter_upwards [hμ] with t ht y hy
    exact hM (mem_image_of_mem _ (mk_mem_prod hy ht))
  · exact integrable_const _
  · filter_upwards [hμ] with t ht y hy using hd y (hTU hy) t ht

local instance {j : ℕ} : NormedAddCommGroup (E →L[ℝ] E [×j]→L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

omit [ProperSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [SecondCountableTopology P] [BorelSpace P] [CompleteSpace F] in
private theorem integral_curry {j : ℕ} {μ : Measure P}
    {q : P → E [×j + 1]→L[ℝ] F} {g : P → E →L[ℝ] E [×j]→L[ℝ] F}
    (hq : Integrable q μ) (hg : Integrable g μ)
    (he : ∀ t v w, g t v w = q t (Fin.cons v w)) :
    (∫ t, g t ∂μ) = (∫ t, q t ∂μ).curryLeft := by
  ext1 v
  rw [ContinuousLinearMap.integral_apply hg]
  have hv : Integrable (fun t => g t v) μ :=
    (ContinuousLinearMap.apply ℝ (E [×j]→L[ℝ] F) v).integrable_comp hg
  ext1 w
  rw [ContinuousMultilinearMap.integral_apply hv]
  change (∫ t, g t v w ∂μ) = (∫ t, q t ∂μ) (Fin.cons v w)
  rw [ContinuousMultilinearMap.integral_apply hq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => he t v w)

omit [SecondCountableTopology P] in
/-- Integrating over a compact phase set commutes with all slow derivatives. -/
public theorem smooth_average {U : Set E} {V : Set P} (hU : IsOpen U) (hV : IsOpen V)
    {S : Set P} (hS : IsCompact S) (hSV : S ⊆ V) {μ : Measure P} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ S) {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t, f (x, t) ∂μ) U ∧
      ∀ j x, x ∈ U →
        iteratedFDeriv ℝ j (fun y => ∫ t, f (y, t) ∂μ) x =
          ∫ t, iteratedFDeriv ℝ j (fun y => f (y, t)) x ∂μ := by
  let q (j : ℕ) (x : E) (t : P) : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F := iteratedFDeriv ℝ j (fun y =>
      f (y, t)) x
  let Q (x : E) (j : ℕ) := ∫ t, q j x t ∂μ
  have hq (j : ℕ) : ContinuousOn (fun z : E × P => q j z.1 z.2) (U ×ˢ V) :=
    joint_partial_jet hU hV hf j
  have hcont (j : ℕ) {x : E} (hx : x ∈ U) : ContinuousOn (q j x) S :=
    (hq j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, hSV ht⟩)
  have hint (j : ℕ) {x : E} (hx : x ∈ U) : Integrable (q j x) μ := by
    have hm : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hμ
    rw [← hm]
    exact (hcont j hx).integrableOn_compact hS
  have hd (j : ℕ) (x : E) (hx : x ∈ U) :
      HasFDerivAt (fun y => Q y j) (Q x (j + 1)).curryLeft x := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
    have hd' := hasFDerivAt_average hU hS hμ (g := q j)
      (g' := fun y t => L (q (j + 1) y t))
      ((hq j).mono (prod_mono (Subset.refl U) hSV))
      (L.continuous.comp_continuousOn ((hq (j + 1)).mono (prod_mono (Subset.refl U) hSV)))
      (fun y hy t ht => by
        have hs : ContDiffAt ℝ ∞ (fun w => f (w, t)) y :=
          (hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hy, hSV ht⟩)).comp y (by fun_prop)
        have hder := (hs.differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast ENat.natCast_lt_top j)).hasFDerivAt
        simpa only [fderiv_iteratedFDeriv, Function.comp_apply, q, L] using hder) hx
    have hμ' : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hμ
    have hLi := (L.continuous.comp_continuousOn (hcont (j + 1) hx)).integrableOn_compact
      (μ := μ) hS
    have hLi' : Integrable (fun t => (L (q (j + 1) x t) : E →L[ℝ] E [×j]→L[ℝ] F)) μ := by
      rw [← hμ']
      exact hLi
    have he := integral_curry (hint (j + 1) hx) hLi' (fun _ _ _ => rfl)
    change (∫ t, L (q (j + 1) x t) ∂μ) = (Q x (j + 1)).curryLeft at he
    rw [he] at hd'
    exact hd'
  have hTaylor : HasFTaylorSeriesUpToOn ∞ (fun x => ∫ t, f (x, t) ∂μ) Q U := by
    refine ⟨?_, fun j _ x hx => (hd j x hx).hasFDerivWithinAt, ?_⟩
    · intro x hx
      let L := continuousMultilinearCurryFin0 ℝ E F
      have he := L.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (hint 0 hx)
      simpa [Q, q, iteratedFDeriv_zero_eq_comp, L] using he.symm
    · exact fun j _ x hx => (hd j x hx).continuousAt.continuousWithinAt
  refine ⟨hTaylor.contDiffOn, fun j x hx => ?_⟩
  have he := hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j)
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) hU.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at he
  exact he.symm

end BoundaryLayers.LocalForm
