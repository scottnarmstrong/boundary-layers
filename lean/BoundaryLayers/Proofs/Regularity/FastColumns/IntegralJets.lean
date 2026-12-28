/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiation of a family of jets under a finite integral. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace BoundaryLayers.FastColumns

variable {E V A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace A] {μ : Measure A}

public theorem integral_jets {S : Set E} (hS : IsOpen S) (f : E → A → V)
    (J : (j : ℕ) → E → A → E [×j]→L[ℝ] V)
    (h₀ : ∀ x ∈ S, J 0 x = fun a => (continuousMultilinearCurryFin0 ℝ E V).symm (f x a))
    (hm : ∀ j x, x ∈ S → AEStronglyMeasurable (J j x) μ)
    (bound : ℕ → A → ℝ) (hi : ∀ j, Integrable (bound j) μ)
    (hb : ∀ j, ∀ᵐ a ∂μ, ∀ x ∈ S, ‖J j x a‖ ≤ bound j a)
    (hd : ∀ j, ∀ᵐ a ∂μ, ∀ x ∈ S, HasFDerivAt (fun y => J j y a)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V (J (j + 1) x a)) x) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, f x a ∂μ) S ∧
      ∀ j x, x ∈ S → iteratedFDeriv ℝ j (fun y => ∫ a, f y a ∂μ) x = ∫ a, J j x a ∂μ := by
  have hInt (j : ℕ) (x : E) (hx : x ∈ S) : Integrable (J j x) μ :=
    (hi j).mono' (hm j x hx) ((hb j).mono fun _ h => h x hx)
  have deriv (j : ℕ) (x : E) (hx : x ∈ S) :
      HasFDerivAt (fun y => ∫ a, J j y a ∂μ)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V
          (∫ a, J (j + 1) x a ∂μ)) x := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V
    let C := L.toContinuousLinearEquiv
    have hc := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
      (E := E [×(j + 1)]→L[ℝ] V) (F := E →L[ℝ] E [×j]→L[ℝ] V)
      (μ := μ) C (J (j + 1) x)
    change (∫ a, L (J (j + 1) x a) ∂μ) = L (∫ a, J (j + 1) x a ∂μ) at hc
    change HasFDerivAt _ (L (∫ a, J (j + 1) x a ∂μ)) _
    rw [← hc]
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (hS.mem_nhds hx)
      (show ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (J j y) μ from
        (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono (hm j))
      (hInt j x hx) (L.continuous.comp_aestronglyMeasurable (hm (j + 1) x hx))
      ?_ (hi (j + 1)) (hd j)
    exact (hb (j + 1)).mono fun a h y hy => by rw [L.norm_map]; exact h y hy
  have eq (j : ℕ) : EqOn (iteratedFDeriv ℝ j (fun y => ∫ a, f y a ∂μ))
      (fun x => ∫ a, J j x a ∂μ) S := by
    induction j with
    | zero =>
      intro x hx
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      change _ = ∫ a, J 0 x a ∂μ
      rw [h₀ x hx]
      exact ((continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.integral_comp_comm
        (f x)).symm
    | succ j ih =>
      intro x hx
      have hs : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
      have he : _ =ᶠ[𝓝 x] _ := hs.mono ih
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq,
        (deriv j x hx).fderiv, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨?_, eq⟩
  apply contDiffOn_of_differentiableOn
  intro j _ x hx
  have hs : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
  apply DifferentiableWithinAt.congr_of_eventuallyEq
    ((deriv j x hx).congr_of_eventuallyEq (hs.mono (eq j))).differentiableAt.differentiableWithinAt
  · exact (nhdsWithin_le_nhds : 𝓝[S] x ≤ 𝓝 x) (hs.mono (iteratedFDerivWithin_of_isOpen j hS))
  · exact iteratedFDerivWithin_of_isOpen j hS hx

end BoundaryLayers.FastColumns
