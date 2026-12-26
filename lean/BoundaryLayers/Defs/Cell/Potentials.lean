/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Torus
public import BoundaryLayers.Defs.Main.HigherOrder

/-! Periodic potential identities for the higher-order expansion. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Spatial coordinate Laplacian with the positive-divergence sign. PROOF §8. -/
def cellLaplacian (u : Field d m) : Field d m :=
  cellDiv (fun i => derivCoord i u)

/-- SZ16 L3557–3567, PROOF §8. The oscillating quantity before the shared cell average. -/
def thirdOrderFlux (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (u₂ : SecondCorrector d m) (k i l : Fin d) (β : Fin m) (y : Point d) : Value m :=
  Φ k i l β y - secondFlux A χ i k l β y - flux A (u₂ k l β) i y

/-- A skew potential for the centered third-order flux. SZ16 L3574–3579, PROOF §8. -/
def HasThirdPotential (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (u₂ : SecondCorrector d m) (Ψ : Fin d → FluxPotential d m) : Prop :=
  (∀ j i k l β, TorusSmooth (Ψ j i k l β) ∧ Integrable (Ψ j i k l β) (torus d) ∧
    average (Ψ j i k l β) = 0 ∧ Ψ j i k l β = -(Ψ i j k l β)) ∧
  ∀ i k l β x, cellDiv (fun j => Ψ j i k l β) x =
    thirdOrderFlux A χ Φ u₂ k i l β x -
      vec (fun α => thirdOrderCoefficient A χ Φ u₂ k i l α β)

end BoundaryLayers
