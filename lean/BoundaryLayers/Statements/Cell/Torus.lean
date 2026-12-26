/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Torus

/-! Bridges between smooth periodic Euclidean lifts and the product torus. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §2, §7 and §8. Reduce to a representative in the half-open cell. -/
def TorusCellRepresentative.Stmt : Prop :=
  ∀ (d : ℕ) (x : Point d), ∃ y ∈ cell d, ∃ z : Fin d → ℤ, x = y + lattice z

/-- PROOF §7. The shared torus measure maps to probability Haar measure. -/
def TorusQuotientMeasure.Stmt : Prop :=
  ∀ d : ℕ, MeasurePreserving (cellQuotient (d := d)) (torus d) volume ∧ torus d Set.univ = 1

/-- PROOF §7. Continuous complex scalar lifts descend to Mathlib's product torus. -/
def TorusContinuousDescend.Stmt : Prop :=
  ∀ (d : ℕ) (u : Point d → ℂ), Continuous u → Periodic u →
    ∃ f : C(UnitAddTorus (Fin d), ℂ), ∀ x, f (cellQuotient x) = u x

/-- PROOF §2 and §7. Derivatives of a smooth periodic lift are smooth, periodic and
integrable on the cell. Their finite-order bounds are uniform over ambient points. -/
def TorusSmoothData.Stmt : Prop :=
  ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : Point d → E), TorusSmooth u →
    (∀ w, TorusSmooth (cellDerivs w u) ∧ Integrable (cellDerivs w u) (torus d)) ∧
    ∀ k : ℕ, ∃ B ≥ 0, CellJetBound k B u

/-- PROOF §2 and §8. With periodic boundary cancellation every coordinate derivative
has zero cell average. -/
def TorusAverageDeriv.Stmt : Prop :=
  ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : Point d → E), TorusSmooth u →
    ∀ i, Integrable (derivCoord i u) (torus d) ∧ average (derivCoord i u) = 0

/-- PROOF §2 and §8. Periodic integration by parts for the real system pairing. -/
def TorusInnerIBP.Stmt : Prop :=
  ∀ (d m : ℕ) (u v : Field d m), TorusSmooth u → TorusSmooth v →
    ∀ i, Integrable (fun x => inner ℝ (derivCoord i u x) (v x)) (torus d) ∧
      Integrable (fun x => inner ℝ (u x) (derivCoord i v x)) (torus d) ∧
      (∫ x, inner ℝ (derivCoord i u x) (v x) ∂torus d) =
        -(∫ x, inner ℝ (u x) (derivCoord i v x) ∂torus d)

end BoundaryLayers
