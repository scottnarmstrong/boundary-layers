/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Data.Surface
public import BoundaryLayers.Defs.Main.Layers

/-! Pointwise evaluation and quantitative comparison of the averaged formulas. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

/-- PROOF §6.5. Every supplied smooth column family gives an integrable torus
integrand for a smooth slice. This includes all unit Dirichlet normals. -/
def DataFiberIntegrable.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m),
    SmoothCoefficients A → IsCorrector (adjoint A) χstar → ∀ n V,
    (DirichletLayers A χstar n V → ∀ g : Field d m, Continuous g →
      Integrable (dirichletIntegrand A H χstar V n g) (torus d)) ∧
    (NeumannLayers A H χstar n V → ∀ g : Point d → Vec (NeumannIndex d m), Continuous g →
      ∀ k, Integrable (neumannMeanIntegrand χstar V n g k) (torus d))

/-- PROOF §§6.5 and 7.6. The coefficient order depends on d and γ.
The constant also uses m, Ω, ℓ and the coefficient bound M. The slow inputs
enter only through rmsC1. -/
def DataDirichletTwoPoint.Stmt : Prop :=
  ∀ (d : ℕ) (γ : ℝ), 2 ≤ d → 0 < γ → ∃ k : ℕ, 1 < k ∧
  ∀ (m : ℕ) (Ω : Domain d) (ℓ M : ℝ), 0 < m → ∃ C > 0,
  ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
    (g : BoundaryInput d (Fin m)) (V : Point d → CylinderCorrector d m),
    Elliptic ℓ A → SmoothCoefficients A → CoefficientBound k M A →
    HasCells A χ χstar H → SmoothDatum g →
    (∀ x ∈ boundary Ω, DirichletLayers A χstar (Ω.normal x) (V x)) →
    DataTwoPointBound Ω γ
      (fun x => average (dirichletIntegrand A H χstar (V x) (Ω.normal x) (fun θ => g (x, θ))))
      (C * rmsC1 Ω g)

/-- PROOF §§6.5 and 7.6. The coefficient order depends on d and γ.
The constant also uses m, Ω, ℓ and M. The formula uses the primal inverse on
the right of the spatially transposed effective block. -/
def DataNeumannTwoPoint.Stmt : Prop :=
  ∀ (d : ℕ) (γ : ℝ), 2 ≤ d → 0 < γ → ∃ k : ℕ, 1 < k ∧
  ∀ (m : ℕ) (Ω : Domain d) (ℓ M : ℝ), 0 < m → ∃ C > 0,
  ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
    (g : BoundaryInput d (NeumannIndex d m)) (V : Point d → CylinderCorrector d m),
    Elliptic ℓ A → SmoothCoefficients A → CoefficientBound k M A →
    HasCells A χ χstar H → SmoothDatum g →
    (∀ x ∈ boundary Ω, Diophantine (Ω.normal x) → NeumannLayers A H χstar (Ω.normal x) (V x)) →
    DataTwoPointBound Ω γ
      (fun x => vec fun (j, k, α) => (neumannPrefactor H (Ω.normal x) j).mulVec
        (fun β => average
          (neumannMeanIntegrand χstar (V x) (Ω.normal x) (fun θ => g (x, θ)) k) β) α)
      (C * rmsC1 Ω g)

/-- PROOF §6.5. The data exist for every smooth datum and supplied cell family.
D keeps the formula everywhere on the boundary. N uses it at every good point. -/
def DataExists.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m → ∀ (Ω : Domain d) (ℓ : ℝ)
    (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
    Elliptic ℓ A → SmoothCoefficients A → HasCells A χ χstar H →
    (∀ g, SmoothDatum g → ∃ u, DirichletData Ω A H χstar g u) ∧
    (∀ g, SmoothDatum g → ∃ u, NeumannData Ω A H χstar g u)

end BoundaryLayers
