/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exponent-two Diophantine constant. -/

@[expose] public section

open Set
noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- The best certificate in [0,1] for a unit normal. AKMP L470–508 and SZ16 L2722–2737. -/
def dioKappa (n : Point d) : ℝ :=
  sInf (insert 1 ((fun z : Fin d → ℤ => ‖project n (lattice z)‖ * ‖lattice z‖ ^ 2) ''
    {z | z ≠ 0}))

/-- A total boundary representative. The extension uses only boundary values of the normal.
SZ16 L2722–2737. -/
def boundaryKappa (Ω : Domain d) (x : Point d) : ℝ := by
  classical
  exact if x ∈ boundary Ω then dioKappa (Ω.normal x) else 1

end BoundaryLayers
