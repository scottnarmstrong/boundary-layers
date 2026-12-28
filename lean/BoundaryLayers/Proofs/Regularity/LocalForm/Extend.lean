/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Smooth extension of localized terms in the local form. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.LocalForm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function which vanishes off a closed set can be extended by zero across the edge of its open domain. -/
public theorem localized_extension {U V S : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hS : IsClosed S) (hSV : U ∩ S ⊆ V) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f (U ∩ V)) (hzero : ∀ x ∈ U ∩ V, x ∉ S → f x = 0)
    {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hb : ∀ j x, x ∈ U ∩ S → ‖iteratedFDeriv ℝ j f x‖ ≤ c j) :
    let F' : E → F := by classical exact V.piecewise f (fun _ => 0)
    ContDiffOn ℝ ∞ F' U ∧ (∀ j x, x ∈ U → ‖iteratedFDeriv ℝ j F' x‖ ≤ c j) ∧
      ∀ x ∈ U, x ∉ S → F' x = 0 := by
  classical
  let F' := V.piecewise f (fun _ => (0 : F))
  have hF' (x : E) (hx : x ∈ U) (hs : x ∉ S) : F' x = 0 := by
    by_cases hxV : x ∈ V
    · change V.piecewise f (fun _ => (0 : F)) x = 0
      rw [piecewise_eq_of_mem _ _ _ hxV]
      exact hzero x ⟨hx, hxV⟩ hs
    · exact piecewise_eq_of_notMem _ _ _ hxV
  have heq (x : E) (hx : x ∈ U) (hs : x ∉ S) : F' =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds hx, hS.isOpen_compl.mem_nhds hs] with y hy hys
    exact hF' y hy hys
  have heq' (x : E) (hx : x ∈ V) : F' =ᶠ[𝓝 x] f := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  refine ⟨fun x hx => ?_, fun j x hx => ?_, hF'⟩
  · by_cases hs : x ∈ S
    · have hxV := hSV ⟨hx, hs⟩
      exact ((hf.contDiffAt ((hU.inter hV).mem_nhds ⟨hx, hxV⟩)).congr_of_eventuallyEq
        (heq' x hxV)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (heq x hx hs)).contDiffWithinAt
  · by_cases hs : x ∈ S
    · rw [((heq' x (hSV ⟨hx, hs⟩)).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      exact hb j x ⟨hx, hs⟩
    · rw [((heq x hx hs).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      simpa using hc j

end BoundaryLayers.LocalForm
