/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cells
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Coordinate and Fourier notation for the periodic cell. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth real-variable periodic data. PROOF §7 and §8. -/
def TorusSmooth (u : Point d → E) : Prop := ContDiff ℝ ∞ u ∧ Periodic u

/-- Ordered coordinate derivatives, including the identity for the empty list. PROOF §7. -/
def cellDerivs : List (Fin d) → (Point d → E) → Point d → E
  | [], u => u
  | i :: is, u => derivCoord i (cellDerivs is u)

/-- A uniform bound on coordinate derivatives through order `k`. PROOF §2 and §7. -/
def CellJetBound (k : ℕ) (B : ℝ) (u : Point d → E) : Prop :=
  ∀ w : List (Fin d), w.length ≤ k → ∀ x, ‖cellDerivs w u x‖ ≤ B

/-- Quotient projection to Mathlib's product torus. PROOF §7. -/
def cellQuotient (x : Point d) : UnitAddTorus (Fin d) := fun i => (x i : UnitAddCircle)

/-- Pullback of the character of the product torus. AKMP L421–468, PROOF §7. -/
def cellCharacter (z : Fin d → ℤ) (x : Point d) : ℂ :=
  UnitAddTorus.mFourier z (cellQuotient x)

/-- Fourier coefficient of a complex scalar lift, using the shared cell measure. PROOF §7. -/
def cellCoeff (u : Point d → ℂ) (z : Fin d → ℤ) : ℂ :=
  average fun x => cellCharacter (-z) x * u x

/-- Symbol of a derivative along the real vector `v`. PROOF §7. -/
def cellSymbol (z : Fin d → ℤ) (v : Point d) : ℂ :=
  (2 * Real.pi * inner ℝ (lattice z) v : ℝ) * Complex.I

/-- Inhomogeneous frequency weight, using the Euclidean lattice norm. PROOF §7. -/
def cellWeight (z : Fin d → ℤ) : ℝ := 1 + ‖lattice z‖

/-- Coordinate divergence with any finite-dimensional real value. PROOF §2 and §8. -/
def cellDiv (F : Fin d → Point d → E) (x : Point d) : E :=
  ∑ i, derivCoord i (F i) x

end BoundaryLayers
