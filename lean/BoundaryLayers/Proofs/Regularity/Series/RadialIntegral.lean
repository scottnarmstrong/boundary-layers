/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiation of the radial averages used in the summation of the series. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace BoundaryLayers.Series

variable {E V T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]

/-- Integrating a smooth family with uniform derivative bounds integrates each derivative. -/
public theorem iteratedFDeriv_integral {U : Set E} (hU : IsOpen U) (f : E → T → V)
    (M : ℕ → ℝ) (hs : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (f · t) U)
    (hm : ∀ j x, x ∈ U → AEStronglyMeasurable (fun t => iteratedFDeriv ℝ j (f · t) x) μ)
    (hb : ∀ j, ∀ᵐ t ∂μ, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (f · t) x‖ ≤ M j)
    (j : ℕ) (x : E) (hx : x ∈ U) :
    iteratedFDeriv ℝ j (fun y => ∫ t, f y t ∂μ) x =
      ∫ t, iteratedFDeriv ℝ j (f · t) x ∂μ := by
  have hi (i : ℕ) {y : E} (hy : y ∈ U) :
      Integrable (fun t => iteratedFDeriv ℝ i (f · t) y) μ :=
    (integrable_const (M i)).mono' (hm i y hy) ((hb i).mono fun t ht => ht y hy)
  induction j generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.integral_comp_comm (f x)).symm
  | succ j ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V
    have hmeas : AEStronglyMeasurable (fun t => fderiv ℝ (iteratedFDeriv ℝ j (f · t)) x) μ := by
      simp only [fderiv_iteratedFDeriv, Function.comp_apply]
      exact L.continuous.comp_aestronglyMeasurable (hm (j + 1) x hx)
    have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y t => iteratedFDeriv ℝ j (f · t) y)
      (F' := fun y t => fderiv ℝ (iteratedFDeriv ℝ j (f · t)) y)
      (bound := fun _ => M (j + 1)) (hU.mem_nhds hx)
      (Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => hm j y hy) (hi j hx) hmeas
      ((hb (j + 1)).mono fun t ht y hy => by rw [norm_fderiv_iteratedFDeriv]; exact ht y hy)
      (integrable_const _)
      (hs.mono fun t ht y hy => by
        have hc : ContDiffAt ℝ ∞ (f · t) y := ht.contDiffAt (hU.mem_nhds hy)
        exact (hc.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)).hasFDerivAt)
    have heq : (fun y => ∫ t, iteratedFDeriv ℝ j (f · t) y ∂μ) =ᶠ[𝓝 x]
        iteratedFDeriv ℝ j (fun y => ∫ t, f y t ∂μ) :=
      Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => (ih y hy).symm
    let k (t : T) := fderiv ℝ (iteratedFDeriv ℝ j (f · t)) x
    have hkb : ∀ᵐ t ∂μ, ‖k t‖ ≤ M (j + 1) := (hb (j + 1)).mono fun t ht => by
      dsimp only [k]
      rw [norm_fderiv_iteratedFDeriv]
      exact ht x hx
    have hfi := Integrable.mono' (f := k) (integrable_const (μ := μ) (M (j + 1))) hmeas hkb
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_succ_apply_left, (hderiv.congr_of_eventuallyEq heq.symm).fderiv,
      ContinuousLinearMap.integral_apply hfi,
      ContinuousMultilinearMap.integral_apply (hfi.apply_continuousLinearMap (v 0)),
      ContinuousMultilinearMap.integral_apply (hi (j + 1) hx)]
    exact integral_congr_ae (Eventually.of_forall fun t => (iteratedFDeriv_succ_apply_left v).symm)

end BoundaryLayers.Series
