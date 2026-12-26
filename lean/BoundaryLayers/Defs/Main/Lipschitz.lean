/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Convergence

/-! Definitions for the Lipschitz theorem and its example. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

/-- One representative is bounded and Lipschitz on the boundary with constant `B`. -/
def BoundaryLipschitzBound {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (u : Point d → Vec ι) (B : ℝ) : Prop :=
  ∃ v : Point d → Vec ι, v =ᵐ[surface Ω] u ∧
    (∀ x ∈ boundary Ω, ‖v x‖ ≤ B) ∧
    ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω, ‖v x - v y‖ ≤ B * dist x y

/-- The `W^{1,∞}` analogue of `SZ17SobolevEstimate`, with the same order of constants. -/
def LipschitzEstimate (ι : Type*) [Fintype ι] (d m : ℕ)
    (IsData : Domain d → Coeff d m → Tensor d m → Corrector d m →
      BoundaryInput d ι → (Point d → Vec ι) → Prop) (k : ℕ) : Prop :=
  ∀ (Ω : Domain d) (ell M : ℝ), ∃ C > 0,
    ∀ (A : Coeff d m) (g : BoundaryInput d ι) χ χstar H gbar,
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → SmoothDatum g →
      HasCells A χ χstar H → IsData Ω A H χstar g gbar →
      HasBoundaryC1Sizes Ω g ∧ Integrable (fun y => (c1Size Ω g y) ^ 2) (torus d) ∧
        BoundaryLipschitzBound Ω gbar (C * rmsC1 Ω g)

/-- The scalar laminate `1 + cos(2π y₁)/50`. -/
def kinkCoefficient (d : ℕ) (hd : 2 ≤ d) : Coeff d 1 := fun y i j =>
  if i = j then (1 + Real.cos (2 * Real.pi * y ⟨0, by omega⟩) / 50) • 1 else 0

/-- The Dirichlet input `sin(2π y₁)`. -/
def kinkDirichlet (d : ℕ) (hd : 2 ≤ d) : BoundaryInput d (Fin 1) := fun z =>
  vec fun _ => Real.sin (2 * Real.pi * z.2 ⟨0, by omega⟩)

/-- The Neumann input with the single entry `g₁₂ = sin(2π y₁)`. -/
def kinkNeumann (d : ℕ) (hd : 2 ≤ d) : BoundaryInput d (NeumannIndex d 1) := fun z =>
  vec fun a => if a.1 = ⟨0, by omega⟩ ∧ a.2.1 = ⟨1, by omega⟩ then
    Real.sin (2 * Real.pi * z.2 ⟨0, by omega⟩) else 0

/-- No representative of `u` is differentiable along the boundary at `p`. -/
def NoDerivativeAt {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (u : Point d → Vec ι) (p : Point d) : Prop :=
  ∀ v : Point d → Vec ι, v =ᵐ[surface Ω] u → ¬ DifferentiableWithinAt ℝ v (boundary Ω) p

end BoundaryLayers
