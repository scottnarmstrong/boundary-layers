/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points

/-! The entry estimates for the homogenized Neumann array of the scalar laminate. -/

@[expose] public section

namespace BoundaryLayers.Laminate.Neumann

def EntriesStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkNeumann d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v, NeumannData Ω (laminate d hd η) H χstar (kinkNeumann d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        ∃ C, ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ → ∀ l k,
          |v x (l, k, 0) + (if l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩ then
            η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x k / axisDistance hd x) else 0)| ≤
              C * axisDistance hd x ^ 2

end BoundaryLayers.Laminate.Neumann
