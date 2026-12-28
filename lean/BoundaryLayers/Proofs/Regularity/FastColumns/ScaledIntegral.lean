/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.IntegralJets
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Power bounds under integration over a segment of linear contractions. -/

noncomputable section

open Set Filter MeasureTheory ContinuousMultilinearMap
open scoped ContDiff Topology BigOperators

namespace BoundaryLayers.FastColumns

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

public theorem scaled_integral {S : Set E} {K : ℝ} {e : ℕ → ℕ} {f : E → V}
    (hS : IsOpen S) (hf : PowerBound S K e f) (_hK : 0 ≤ K)
    (L : ℝ → E →L[ℝ] E) (hc : Continuous L)
    (hmap : ∀ a ∈ Icc (0 : ℝ) 1, MapsTo (L a) S S)
    (hn : ∀ a ∈ Icc (0 : ℝ) 1, ‖L a‖ ≤ 1) :
    PowerBound S K e (fun x => ∫ a in Icc (0 : ℝ) 1, f (L a x)) := by
  let I := Icc (0 : ℝ) 1
  let μ := volume.restrict I
  let J (j : ℕ) (x : E) (a : ℝ) :=
    (iteratedFDeriv ℝ j f (L a x)).compContinuousLinearMap (fun _ => L a)
  have hcomp (j : ℕ) (a : ℝ) (ha : a ∈ I) (x : E) (hx : x ∈ S) :
      iteratedFDeriv ℝ j (fun y => f (L a y)) x = J j x a := by
    let S' := L a ⁻¹' S
    have hS' : IsOpen S' := hS.preimage (L a).continuous
    have hx' : x ∈ S' := hmap a ha hx
    rw [← iteratedFDerivWithin_of_isOpen j hS' hx']
    change iteratedFDerivWithin ℝ j (f ∘ L a) (L a ⁻¹' S) x = _
    rw [(L a).iteratedFDerivWithin_comp_right hf.1 hS.uniqueDiffOn hS'.uniqueDiffOn
      (hmap a ha hx) (by simp)]
    rw [iteratedFDerivWithin_of_isOpen j hS (hmap a ha hx)]
  have hJ (j : ℕ) (x : E) (hx : x ∈ S) : ContinuousOn (J j x) I := by
    have hjet : ContinuousOn (iteratedFDeriv ℝ j f) S := by
      refine (hf.1.continuousOn_iteratedFDerivWithin (m := j) (by simp)
        hS.uniqueDiffOn).congr ?_
      exact (iteratedFDerivWithin_of_isOpen j hS).symm
    let M := compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin j => E) (fun _ : Fin j => E) V
    have hscale : Continuous fun a : ℝ => M (fun _ => L a) :=
      (map_continuous M).comp (continuous_pi fun _ => hc)
    have hev : Continuous fun a : ℝ => L a x := hc.clm_apply continuous_const
    exact hscale.continuousOn.clm_apply (hjet.comp hev.continuousOn (fun a ha => hmap a ha hx))
  have hbound (j : ℕ) (a : ℝ) (ha : a ∈ I) (x : E) (hx : x ∈ S) :
      ‖J j x a‖ ≤ K ^ e j := by
    refine (norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : (∏ i : Fin j, ‖L a‖) ≤ 1 := by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) (hn a ha)
    exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans (hf.2 j _ (hmap a ha hx))
  have hder (j : ℕ) (a : ℝ) (ha : a ∈ I) (x : E) (hx : x ∈ S) :
      HasFDerivAt (fun y => J j y a)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V (J (j + 1) x a)) x := by
    have hdiff : ContDiffOn ℝ ∞ (fun y => f (L a y)) S :=
      hf.1.comp (L a).contDiff.contDiffOn (hmap a ha)
    have h := ((hdiff.contDiffAt (hS.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (show (j : ℕ∞ω) < (∞ : ℕ∞ω) from by exact_mod_cast ENat.natCast_lt_top j)).hasFDerivAt
    rw [fderiv_iteratedFDeriv, Function.comp_apply, hcomp (j + 1) a ha x hx] at h
    have hs : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
    exact h.congr_of_eventuallyEq (hs.mono fun y hy => (hcomp j a ha y hy).symm)
  have hμ : μ Set.univ = 1 := by simp [μ, I, Real.volume_Icc]
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hI : ∀ᵐ a ∂μ, a ∈ I := ae_restrict_mem measurableSet_Icc
  obtain ⟨hsmooth, hjet⟩ := integral_jets (μ := μ) hS (fun x a => f (L a x)) J
    (fun x hx => funext fun a => by
      simp only [J, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      ext v
      rfl)
    (fun j x hx => (hJ j x hx).aestronglyMeasurable measurableSet_Icc)
    (fun j _ => K ^ e j) (fun _ => integrable_const _)
    (fun j => hI.mono (hbound j)) (fun j => hI.mono (hder j))
  refine ⟨hsmooth, fun j x hx => ?_⟩
  change ‖iteratedFDeriv ℝ j (fun y => ∫ a, f (L a y) ∂μ) x‖ ≤ _
  rw [hjet j x hx]
  have hmajor : Integrable (fun _ : ℝ => K ^ e j) μ := integrable_const _
  refine (norm_integral_le_of_norm_le hmajor (hI.mono fun a ha => hbound j a ha x hx)).trans_eq ?_
  rw [integral_const, measureReal_def, hμ]
  norm_num

end BoundaryLayers.FastColumns
