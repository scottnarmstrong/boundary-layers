/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Cylinder

/-! Boundary data for the two layer classes. -/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Tangential divergence datum with the outward conormal sign. PROOF §§6.3 and 7.1–7.2. -/
def liftTangentDatum (n : Point d) (f : Fin d → Fin d → Field d m) : Field d m :=
  fun θ => ∑ i, ∑ j, fderiv ℝ (f i j) θ (tangent n i j)

end BoundaryLayers
