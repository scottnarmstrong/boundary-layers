/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletDense
import BoundaryLayers.Proofs.Cell.Effective.Main

/-! One scalar cell family shared by the Dirichlet and the Neumann parts of the example. -/

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- Choose the cell data through the elliptic interval, with smooth columns for all parameters. -/
public theorem dense_cells {a : Point d → ℝ} (ha : TorusSmooth a)
    {S : ℝ} (hS : ∀ y, |a y| ≤ S) :
    ∃ (χ χstar : ℝ → Corrector d 1) (H : ℝ → Tensor d 1),
      (∀ η ∈ parameterInterval S, HasCells (denseCoefficient a η) (χ η) (χstar η) (H η)) ∧
      (∀ η l, TorusSmooth (χ η l 0)) ∧ (∀ η l, TorusSmooth (χstar η l 0)) := by
  classical
  have h (η : parameterInterval S) := CellHasCells.proof d 1 (1 / 2) (denseCoefficient a η)
    (coefficient_elliptic hS η.property) (coefficient_smooth ha η)
  choose χ χstar H hc using h
  let X (η : ℝ) : Corrector d 1 := if hη : η ∈ parameterInterval S then χ ⟨η, hη⟩ else 0
  let Xstar (η : ℝ) : Corrector d 1 := if hη : η ∈ parameterInterval S then χstar ⟨η, hη⟩ else 0
  let T (η : ℝ) : Tensor d 1 := if hη : η ∈ parameterInterval S then H ⟨η, hη⟩ else 0
  have hcell (η : ℝ) (hη : η ∈ parameterInterval S) :
      HasCells (denseCoefficient a η) (X η) (Xstar η) (T η) := by
    simpa only [X, Xstar, T, dite_eq_left hη] using (hc ⟨η, hη⟩).1
  refine ⟨X, Xstar, T, hcell, fun η l => ?_, fun η l => ?_⟩
  · by_cases hη : η ∈ parameterInterval S
    · exact ⟨((hcell η hη).1 l 0).1, ((hcell η hη).1 l 0).2.1⟩
    · simp only [X, dite_eq_right hη]
      exact ⟨contDiff_const, fun _ _ => rfl⟩
  · by_cases hη : η ∈ parameterInterval S
    · exact ⟨((hcell η hη).2.1 l 0).1, ((hcell η hη).2.1 l 0).2.1⟩
    · simp only [Xstar, dite_eq_right hη]
      exact ⟨contDiff_const, fun _ _ => rfl⟩

end BoundaryLayers.DenseKinks
