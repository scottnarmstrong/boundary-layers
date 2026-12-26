/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Potentials
public import BoundaryLayers.Defs.Found.Problems
public import BoundaryLayers.Defs.Main.Convergence

/-! Literal terms of the second-order Neumann residual. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- SZ16 L3543–3552, PROOF §8. The second corrector before multiplication by ε². -/
def rateSecondOrderTerm (ψ : SecondCorrector d m) (ε : ℝ) (u : Field d m) : Field d m :=
  fun x => ∑ k, ∑ l, ∑ β, derivCoord k (derivCoord l u) x β • ψ k l β (ε⁻¹ • x)

/-- SZ16 L3734–3738, PROOF §8.1(1). The tangential primitive before multiplying by ε. -/
def rateHigherPrimitive (Φ : FluxPotential d m) (u : Field d m) :
    BoundaryInput d (NeumannIndex d m) :=
  fun (x, θ) => vec fun (i, k, α) =>
    -(1 / 2 : ℝ) * ∑ l, ∑ β, Φ k i l β θ α * derivCoord l u x β

/-- SZ16 L3557–3567, PROOF §8.1(2). The mean third-order flux. -/
def rateHigherMeanFlux (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (ψ : SecondCorrector d m) (u : Field d m) : FluxField d m :=
  fun x => vec fun (i, α) => ∑ k, ∑ l, ∑ β,
    thirdOrderCoefficient A χ Φ ψ k i l α β * derivCoord k (derivCoord l u) x β

/-- SZ16 L3561–3579, PROOF §8.1(3). The oscillation of the third-order flux. -/
def rateHigherOscFlux (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (ψ : SecondCorrector d m) (ε : ℝ) (u : Field d m) : FluxField d m :=
  fun x => vec fun (i, α) => ∑ k, ∑ l, ∑ β,
    (thirdOrderIntegrand A χ Φ ψ k i l α β (ε⁻¹ • x) -
      thirdOrderCoefficient A χ Φ ψ k i l α β) * derivCoord k (derivCoord l u) x β

/-- SZ16 L3548–3552, PROOF §8.1(4). The last flux, before multiplication by −ε². -/
def rateHigherLastFlux (A : Coeff d m) (ψ : SecondCorrector d m) (ε : ℝ)
    (u : Field d m) : FluxField d m :=
  fun x => vec fun (i, α) => ∑ j, ∑ k, ∑ l, ∑ γ, ∑ β,
    oscillating A ε x i j α γ * ψ k l β (ε⁻¹ • x) γ *
      derivCoord j (derivCoord k (derivCoord l u)) x β

/-- PROOF §8.1(2–4). The strong equations of a smooth problem with a natural flux. -/
def RateNaturalNeumann (Ω : Domain d) (A : Coeff d m) (G : FluxField d m)
    (u : Field d m) : Prop :=
  ClassicalNeumann Ω A (-fluxDiv G) (normalFlux Ω.normal G) u

/-- SZ16 L3495–3506, PROOF §8.3. Tangential differentiation of the effective
primitive with its weak gradient, followed by addition of the mean flux. -/
def rateHigherGstar (Ω : Domain d) (G : FluxField d m)
    (D : Point d → Vec (NeumannIndex d m × Fin d)) : Field d m :=
  fun x => normalFlux Ω.normal G x + vec fun α =>
    ∑ i, ∑ j, inner ℝ (row (D x) (i, j, α)) (tangent (Ω.normal x) i j)

end BoundaryLayers
