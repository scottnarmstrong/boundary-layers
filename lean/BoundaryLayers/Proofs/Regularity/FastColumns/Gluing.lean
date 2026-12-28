/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
import Mathlib.Topology.MetricSpace.Thickening

/-! Power bounds for compatible local continuations. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.FastColumns

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

public theorem glue_powerBound {Z : Set E} {r K : ℝ} {e : ℕ → ℕ}
    (f : Z → E → V) (hf : ∀ z : Z, PowerBound (Metric.ball (z : E) r) K e (f z))
    (agree : ∀ z w : Z, ∀ x ∈ Metric.ball (z : E) r ∩ Metric.ball (w : E) r,
      f z x = f w x) :
    ∃ g : E → V, PowerBound (Metric.thickening r Z) K e g ∧
      ∀ z : Z, EqOn g (f z) (Metric.ball (z : E) r) := by
  classical
  have cover (x : E) (hx : x ∈ Metric.thickening r Z) : ∃ z : Z, x ∈ Metric.ball (z : E) r := by
    rw [Metric.thickening_eq_biUnion_ball] at hx
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨z,hz⟩,hx⟩
  have sub (z : Z) : Metric.ball (z : E) r ⊆ Metric.thickening r Z := by
    rw [Metric.thickening_eq_biUnion_ball]
    intro x hx
    exact mem_iUnion₂.mpr ⟨(z : E), z.property, hx⟩
  let g := fun x => if hx : x ∈ Metric.thickening r Z then f (cover x hx).choose x else 0
  have hg (z : Z) : EqOn g (f z) (Metric.ball (z : E) r) := by
    intro x hx
    have hxt := sub z hx
    simp only [g, dite_eq_left hxt]
    exact agree _ _ x ⟨(cover x hxt).choose_spec, hx⟩
  have local_eq (x : E) (hx : x ∈ Metric.thickening r Z) :
      ∃ z : Z, x ∈ Metric.ball (z : E) r ∧ g =ᶠ[𝓝 x] f z := by
    obtain ⟨z, hz⟩ := cover x hx
    have hm : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball (z : E) r := Metric.isOpen_ball.mem_nhds hz
    exact ⟨z, hz, hm.mono (hg z)⟩
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · intro x hx
    obtain ⟨z, hz, he⟩ := local_eq x hx
    exact (((hf z).1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq he).contDiffWithinAt
  · intro j x hx
    obtain ⟨z, hz, he⟩ := local_eq x hx
    rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact (hf z).2 j x hz

end BoundaryLayers.FastColumns
