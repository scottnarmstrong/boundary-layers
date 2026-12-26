/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Data.Comparison
public import BoundaryLayers.Defs.Lift.Boundary

/-! Boundary flux and tangential derivatives of a layer, and the phase kernel of the Neumann
data. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The outward boundary flux of a layer. NOTE §2. -/
abbrev traceFlux (A : Coeff d m) (n : Point d) (v : LiftFunction d m) : Field d m :=
  dataFaceFlux n (liftFlux A n v)

/-- All tangential derivatives of the phase trace. NOTE §2. -/
def traceTangents (n : Point d) (v : LiftFunction d m) :
    Point d → Vec (NeumannIndex d m) :=
  fun θ => vec fun (i, j, α) =>
    fderiv ℝ (fun y => v (y, 0)) θ (tangent n i j) α

/-- Matrix entries of the Neumann phase kernel, directly from neumannMeanIntegrand and
neumannPrefactor. NOTE §2. -/
def traceNeumannKernel (χstar : Corrector d m) (H : Tensor d m)
    (V : CylinderCorrector d m) (n θ : Point d) (o a : NeumannIndex d m) : ℝ :=
  ∑ β, neumannPrefactor H n o.1 o.2.2 β *
    fderiv ℝ (fun y => affine o.2.1 β y + χstar o.2.1 β y + V o.2.1 β (y, 0))
      θ (tangent n a.1 a.2.1) a.2.2

end BoundaryLayers
