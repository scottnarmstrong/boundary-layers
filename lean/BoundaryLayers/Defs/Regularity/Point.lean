/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points

/-! Expansions at the rational normals for one set of data, without control of the constants. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

/-- Expansions of every order at every point `x₀` with rational normal `ν = direction k`, in powers of the distance `r`
of the normal from `ν`, with coefficients which are smooth functions of the direction `ω`. The constants `c l` do not
depend on `x₀`. -/
def RationalExpansion (ι : Type) [Fintype ι] (D m : ℕ)
    (IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop) : Prop :=
  ∀ (Ω : Domain (D + 1)) (ell : ℝ) (A : Coeff (D + 1) m) (g : BoundaryInput (D + 1) ι) χ χstar H gbar v,
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g → HasCells A χ χstar H → IsData Ω A H χstar g gbar →
    ContinuousDatum Ω gbar v →
    ∃ c : ℕ → ℝ, ∀ (k : Fin (D + 1) → ℤ), ∀ x₀ ∈ boundary Ω, PrimitiveVector k → Ω.normal x₀ = direction k →
      ∃ β : ℕ → Point (D + 1) → Vec ι, (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (β i) {ω | ω ≠ 0}) ∧ (∀ ω, β 0 ω = v x₀) ∧
        ∀ l ω r, ∀ x ∈ boundary Ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r → r ≤ 1 / 2 →
          Ω.normal x = nearPoint (direction k) ω r →
          ‖v x - ∑ i ∈ Finset.range (l + 1), r ^ i • β i ω‖ ≤ c l * ‖lattice k‖ ^ l * r ^ (l + 1)

end BoundaryLayers
