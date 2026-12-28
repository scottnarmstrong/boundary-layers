/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Structure

/-! Local coordinates of the boundary. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

/-- There are smooth local coordinates near every boundary point, and in such coordinates differentiability along the
boundary is differentiability. The continuous representative of a function on the boundary is unique. -/
def RegCharts.Stmt : Prop :=
  ∀ (D : ℕ) (Ω : Domain (D + 1)), 1 ≤ D →
    (∀ x ∈ boundary Ω, ∃ (U : Set (Point D)) (ψ : Point D → Point (D + 1)), BoundaryChart Ω U ψ ∧ x ∈ ψ '' U) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set (Point D)) (ψ : Point D → Point (D + 1))
      (v : Point (D + 1) → V), BoundaryChart Ω U ψ → ∀ y ∈ U,
      (DifferentiableAt ℝ (v ∘ ψ) y ↔ DifferentiableWithinAt ℝ v (boundary Ω) (ψ y))) ∧
    ∀ (ι : Type) [Fintype ι] (gbar v w : Point (D + 1) → Vec ι), ContinuousDatum Ω gbar v → ContinuousDatum Ω gbar w →
      Set.EqOn v w (boundary Ω)

end BoundaryLayers
