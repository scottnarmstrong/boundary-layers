/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones

/-! Analytic dependence of the limits of the layers on a parameter of the coefficient. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The coefficients `A₀ + η A₁`. -/
def affineFamily (A₀ A₁ : Coeff d m) (η : ℝ) : Coeff d m := fun y i j => A₀ y i j + η • A₁ y i j

/-- A family of arrays of Fourier coefficients which is a real analytic function of the parameter near `η₀`, in every
Sobolev norm. -/
def AnalyticFamily {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (η₀ : ℝ) (X : ℝ → PhaseMode d → F) : Prop :=
  ∀ s : ℕ, ∃ X' : ℝ → PhaseSeq d F, AnalyticAt ℝ X' η₀ ∧ ∀ᶠ η in 𝓝 η₀, ∀ k, X' η k = (phaseWeight 1 s k : ℂ) • X η k

/-- The cell correctors, the homogenized coefficient and the potentials of the flux are analytic. -/
def RegCellAnalytic.Stmt : Prop :=
  ∀ (d m : ℕ) (ell η₀ : ℝ) (A₀ A₁ : Coeff d m) (χ χstar : ℝ → Corrector d m) (H : ℝ → Tensor d m), 2 ≤ d →
    SmoothCoefficients A₀ → SmoothCoefficients A₁ → Elliptic ell (affineFamily A₀ A₁ η₀) →
    (∀ᶠ η in 𝓝 η₀, HasCells (affineFamily A₀ A₁ η) (χ η) (χstar η) (H η)) →
    (∀ l β, AnalyticFamily η₀ fun η => phaseSlice (χ η l β)) ∧
    (∀ l β, AnalyticFamily η₀ fun η => phaseSlice (χstar η l β)) ∧
    (∀ i j α β, AnalyticAt ℝ (fun η => H η i j α β) η₀) ∧
    ∃ b : ℝ → Fin d → Fin m → Fin d → Fin d → Field d m, ∀ l β, (∀ i j, AnalyticFamily η₀ fun η =>
      phaseSlice (b η l β i j)) ∧ ∀ᶠ η in 𝓝 η₀, (∀ i j, TorusSmooth (b η l β i j)) ∧ ∀ n θ, ‖n‖ = 1 →
        liftTangentDatum n (b η l β) θ = neumannLiftDatum (affineFamily A₀ A₁ η) (H η) (χstar η) n l β θ

/-- The limits and the currents of the layers at a rational direction are analytic, if the inputs are. -/
def RegTailAnalytic.Stmt : Prop :=
  ∀ (D m : ℕ) (ell η₀ : ℝ) (A₀ A₁ : Coeff (D + 1) m) (k : Fin (D + 1) → ℤ), 1 ≤ D → SmoothCoefficients A₀ →
    SmoothCoefficients A₁ → Elliptic ell (affineFamily A₀ A₁ η₀) → PrimitiveVector k →
    (∀ f φ : ℝ → Field (D + 1) m, (∀ η, TorusSmooth (f η)) → (AnalyticFamily η₀ fun η => phaseSlice (f η)) →
      (∀ᶠ η in 𝓝 η₀, LayerLimit (affineFamily A₀ A₁ η) (direction k) (f η) (φ η)) →
      AnalyticFamily η₀ fun η => phaseSlice (φ η)) ∧
    ∀ (g : ℝ → Fin (D + 1) → Fin (D + 1) → Field (D + 1) m) (J : ℝ → Point (D + 1) → Vec (Fin (D + 1) × Fin m)),
      (∀ η i j, TorusSmooth (g η i j)) → (∀ i j, AnalyticFamily η₀ fun η => phaseSlice (g η i j)) →
      (∀ᶠ η in 𝓝 η₀, LayerCurrent (affineFamily A₀ A₁ η) (direction k) (g η) (J η)) →
      AnalyticFamily η₀ fun η => phaseSlice (J η)

end BoundaryLayers
