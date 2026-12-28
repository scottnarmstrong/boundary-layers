/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The smooth divided difference used at a center of the local cone series. -/

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.LocalForm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

@[expose] public def segmentDomain (U : Set E) : Set (E × E) :=
  {z | ∀ t ∈ Icc (0 : ℝ) 1, z.1 + t • z.2 ∈ U}

@[expose] public def dividedDiff (n : E → F) (z : E × E) : E →L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ n (z.1 + t • z.2)

omit [ProperSpace E] in
public theorem isOpen_segmentDomain {U : Set E} (hU : IsOpen U) :
    IsOpen (segmentDomain U) := by
  let W := (fun p : (E × E) × ℝ => p.1.1 + p.2 • p.1.2) ⁻¹' U
  have hW : IsOpen W := hU.preimage (by fun_prop)
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hzW : {z} ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have he : x = z := mem_singleton_iff.mp hx
    subst x
    exact hz t ht
  obtain ⟨A, B, hA, _, hzA, htB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hzW
  exact mem_of_superset (hA.mem_nhds (hzA rfl)) fun x hx t ht =>
    hAB (show (x, t) ∈ A ×ˢ B from ⟨hx, htB ht⟩)

public theorem contDiffOn_dividedDiff {U : Set E} {n : E → F} (hU : IsOpen U)
    (hn : ContDiffOn ℝ ∞ n U) :
    ContDiffOn ℝ ∞ (dividedDiff n) (segmentDomain U) := by
  let V : Set ((E × E) × ℝ) := (fun p => p.1.1 + p.2 • p.1.2) ⁻¹' U
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ n) U :=
    hn.fderiv_of_isOpen hU (by simp)
  have hf : ContDiffOn ℝ ∞ (fun p : (E × E) × ℝ =>
      fderiv ℝ n (p.1.1 + p.2 • p.1.2)) V :=
    hd.comp (by fun_prop) (mapsTo_preimage _ _)
  intro z hz
  obtain ⟨A, B, hA, hB, hzA, htB, hAB⟩ := generalized_tube_lemma
    (isCompact_singleton (x := z)) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hV
    (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have he : x = z := mem_singleton_iff.mp hx
      subst x
      exact hz t ht)
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc _ _
  have hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hs := (smooth_average hA hB isCompact_Icc htB hμ (hf.mono hAB)).1
  have he : dividedDiff n = (fun z : E × E =>
      ∫ t, fderiv ℝ n (z.1 + t • z.2) ∂μ) := by
    funext p
    rw [dividedDiff, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [he]
  exact (hs.contDiffAt (hA.mem_nhds (hzA rfl))).contDiffWithinAt

omit [ProperSpace E] in
public theorem dividedDiff_zero (n : E → F) (a : E) :
    dividedDiff n (a, 0) = fderiv ℝ n a := by
  simp [dividedDiff]

omit [ProperSpace E] in
public theorem dividedDiff_apply {U : Set E} {n : E → F} (hU : IsOpen U)
    (hn : ContDiffOn ℝ ∞ n U) {z : E × E} (hz : z ∈ segmentDomain U) :
    dividedDiff n z z.2 = n (z.1 + z.2) - n z.1 := by
  let f := fun t : ℝ => n (z.1 + t • z.2)
  let f' := fun t : ℝ => fderiv ℝ n (z.1 + t • z.2) z.2
  have hdiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (f' t) t := by
    have hh : HasDerivAt (fun r : ℝ => z.1 + r • z.2) z.2 t := by
      simpa using ((hasDerivAt_id t).smul_const z.2).const_add z.1
    exact ((hn.contDiffAt (hU.mem_nhds (hz t ht))).differentiableAt (by simp))
      |>.hasFDerivAt.comp_hasDerivAt t hh
  have hnd : ContDiffOn ℝ ∞ (fderiv ℝ n) U := hn.fderiv_of_isOpen hU (by simp)
  have hd : ContinuousOn (fun t : ℝ => fderiv ℝ n (z.1 + t • z.2)) (Icc 0 1) :=
    hnd.continuousOn.comp (by fun_prop) hz
  have hdi := hd.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint : IntervalIntegrable f' volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ F z.2).continuous.comp_continuousOn hd)
      |>.intervalIntegrable_of_Icc zero_le_one
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (by simpa [uIcc_of_le zero_le_one] using hdiff) hint
  unfold dividedDiff
  change (ContinuousLinearMap.apply ℝ F z.2) (∫ t in (0 : ℝ)..1, fderiv ℝ n (z.1 + t • z.2)) = _
  rw [← (ContinuousLinearMap.apply ℝ F z.2).intervalIntegral_comp_comm hdi]
  simpa [f, f'] using hft

end BoundaryLayers.LocalForm
