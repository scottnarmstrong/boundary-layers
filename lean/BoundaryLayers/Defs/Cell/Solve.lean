/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Torus
public import BoundaryLayers.Defs.Main.BoundaryNorms

/-! Smooth and finite-dimensional variational cell problems. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Smooth normalized periodic unknown. PROOF §2 and §8. -/
def CellUnknown (u : Field d m) : Prop :=
  TorusSmooth u ∧ Integrable u (torus d) ∧ average u = 0

/-- Torus variational equation with the sign convention `Lu = div F + g`.
Tests may be restricted to a trigonometric space. PROOF §2 and §8. -/
def CellVariational (A : Coeff d m) (F : Fin d → Field d m) (g u : Field d m)
    (V : Set (Field d m)) : Prop :=
  ∀ v ∈ V, (∫ y, ∑ i, inner ℝ (derivCoord i v y) (flux A u i y) ∂torus d) =
    (∫ y, inner ℝ (v y) (g y) - ∑ i, inner ℝ (derivCoord i v y) (F i y) ∂torus d)

/-- Real trigonometric trial and test space with all frequencies in `0 < |z| ≤ N`.
Its generators use the real and imaginary parts. PROOF §2 and §8. -/
def cellModes (d m N : ℕ) : Submodule ℝ (Field d m) :=
  Submodule.span ℝ {u | ∃ (z : Fin d → ℤ) (β : Fin m),
    z ≠ 0 ∧ ‖lattice z‖ ≤ (N : ℝ) ∧
    (u = (fun y => (cellCharacter z y).re • basis β) ∨
      u = (fun y => (cellCharacter z y).im • basis β))}

/-- L² norm of the gradient in the Euclidean product of the spatial and system slots.
PROOF §2 and §8. -/
def cellGradNorm (u : Field d m) : ℝ :=
  Real.sqrt (average fun x => ∑ i, ‖derivCoord i u x‖ ^ 2)

end BoundaryLayers
