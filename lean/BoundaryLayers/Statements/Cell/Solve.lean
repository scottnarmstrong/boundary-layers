/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Solve

/-! Normalized periodic elliptic equations. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §2 and §8. Smooth normalized solvability for systems with the natural
mean-zero compatibility for the volume source. -/
def TorusPeriodicSolve.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m) (F : Fin d → Field d m) (g : Field d m),
    Elliptic ell A → SmoothCoefficients A → (∀ i, TorusSmooth (F i)) → CellUnknown g →
    ∃ u : Field d m, CellUnknown u ∧ ∀ x, ellipticOp A u x = cellDiv F x + g x

/-- PROOF §2 and §8. Energy estimate for any smooth normalized solution.
The coefficient depends only on the lower ellipticity bound. -/
def TorusPeriodicEnergy.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m) (F : Fin d → Field d m) (g u : Field d m),
    Elliptic ell A → SmoothCoefficients A → (∀ i, TorusSmooth (F i)) → TorusSmooth g →
    CellUnknown u → (∀ x, ellipticOp A u x = cellDiv F x + g x) →
    cellGradNorm u ≤ ell⁻¹ * ((∑ i, normLp 2 (torus d) (F i)) +
      (2 * Real.pi)⁻¹ * normLp 2 (torus d) g)

/-- PROOF §2 and §8. The zero mean fixes the additive constant for any two smooth solutions. -/
def TorusPeriodicUnique.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m) (u v : Field d m),
    Elliptic ell A → SmoothCoefficients A → CellUnknown u → CellUnknown v →
    (∀ x, ellipticOp A u x = ellipticOp A v x) → u = v

/-- PROOF §2 and §8. Quantitative smoothness of the normalized solution.
The constant depends only on `d,m,k,ell,M`. -/
def TorusPeriodicBounds.Stmt : Prop :=
  ∀ (d m k : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    let s := k + d + 2
    ∀ (A : Coeff d m) (F : Fin d → Field d m) (g u : Field d m) (B : ℝ),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound s M A →
      (∀ i, TorusSmooth (F i) ∧ CellJetBound s B (F i)) →
      TorusSmooth g → CellJetBound s B g → CellUnknown u →
      (∀ x, ellipticOp A u x = cellDiv F x + g x) → CellJetBound k (C * B) u

end BoundaryLayers
