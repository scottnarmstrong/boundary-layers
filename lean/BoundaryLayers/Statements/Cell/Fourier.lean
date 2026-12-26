/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Solve

/-! Fourier calculus on the period-one cell. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §7 and §8. The character is the smooth exponential with the (2π) normalization. -/
def TorusCharacterCalc.Stmt : Prop :=
  ∀ (d : ℕ) (z : Fin d → ℤ), TorusSmooth (cellCharacter z) ∧
    (∀ x, ‖cellCharacter z x‖ = 1) ∧
    ∀ x v, fderiv ℝ (cellCharacter z) x v = cellSymbol z v * cellCharacter z x

/-- PROOF §7. Scalar complex Fourier differentiation in any constant real direction. -/
def TorusFourierDerivative.Stmt : Prop :=
  ∀ (d : ℕ) (u : Point d → ℂ), TorusSmooth u →
    ∀ (v : Point d) (z : Fin d → ℤ),
      cellCoeff (fun x => fderiv ℝ u x v) z = cellSymbol z v * cellCoeff u z

/-- PROOF §7. Square summability of the Fourier coefficients with the same cell integral
as Mathlib's scalar Parseval identity. -/
def TorusParseval.Stmt : Prop :=
  ∀ (d : ℕ) (u : Point d → ℂ), TorusSmooth u →
    Integrable (fun x => ‖u x‖ ^ 2) (torus d) ∧
    HasSum (fun z => ‖cellCoeff u z‖ ^ 2) (average fun x => ‖u x‖ ^ 2)

/-- PROOF §7. Absolute coefficient sums with polynomial weights. The constant depends
only on `d,k`, with derivatives of the input through order `k+d+2`. -/
def TorusFourierDecay.Stmt : Prop :=
  ∀ (d k : ℕ), ∃ C > 0, ∀ (u : Point d → ℂ) (B : ℝ),
    TorusSmooth u → CellJetBound (k + d + 2) B u →
    let a := fun z => cellWeight z ^ k * ‖cellCoeff u z‖
    Summable a ∧ ∑' z, a z ≤ C * B

/-- PROOF §7, §8. Pointwise recovery from the coefficients of a smooth periodic lift. -/
def TorusFourierInversion.Stmt : Prop :=
  ∀ (d : ℕ) (u : Point d → ℂ), TorusSmooth u →
    ∀ x, HasSum (fun z => cellCoeff u z * cellCharacter z x) (u x)

/-- PROOF §2 and §8. Rapidly decreasing coefficient sequences synthesize smooth lifts.
The multiplier identity also gives a bound for every ordered coordinate derivative. -/
def TorusFourierSynthesis.Stmt : Prop :=
  ∀ (d : ℕ) (a : (Fin d → ℤ) → ℂ),
    (∀ k : ℕ, Summable (fun z => cellWeight z ^ k * ‖a z‖)) →
    let u := fun x : Point d => ∑' z, a z * cellCharacter z x
    TorusSmooth u ∧ (∀ z, cellCoeff u z = a z) ∧
      ∀ w : List (Fin d), ∀ x,
        HasSum (fun z => a z * (w.map (fun i => cellSymbol z (basis i))).prod *
          cellCharacter z x) (cellDerivs w u x)

/-- PROOF §2, §7 and §8. For smooth real system data, `k+d+2` L² derivative orders
control the pointwise derivatives through order `k`. The constant depends on `d,m,k`. -/
def TorusSobolev.Stmt : Prop :=
  ∀ (d m k : ℕ), ∃ C > 0, ∀ (u : Field d m) (B : ℝ), TorusSmooth u →
    (∀ w : List (Fin d), w.length ≤ k + d + 2 →
      LpBound 2 (torus d) (cellDerivs w u) B) →
    CellJetBound k (C * B) u

/-- PROOF §2 and §8. The unit cell Poincaré estimate for normalized real fields.
The factor is (1/(2π)), independent of system size and spatial dimension. -/
def TorusPoincare.Stmt : Prop :=
  ∀ (d m : ℕ) (u : Field d m), CellUnknown u →
    LpBound 2 (torus d) u ((2 * Real.pi)⁻¹ * cellGradNorm u)

end BoundaryLayers
