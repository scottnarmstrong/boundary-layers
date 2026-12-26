/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Expansion
public import BoundaryLayers.Defs.Bdry.Comparison
public import BoundaryLayers.Defs.Main.Convergence

/-! Boundary pairings in the adjoint reduction of oscillating data. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- PROOF §§6.1 and 6.4. The leading Dirichlet pairing, using the outward
normal derivative of the homogenized adjoint test. -/
def bdryDirichletIntegrand (Ω : Domain d) (Astar : Coeff d m)
    (U : Corrector d m) (g φ₀ : Field d m) (x : Point d) : ℝ :=
  let n := Ω.normal x
  inner ℝ (g x) (∑ β, (fderiv ℝ φ₀ x n) β • bdryNormalFactor Astar U n β x)

/-- PROOF §§5.3 and 6.2. All tangential derivatives of a test in the Neumann array order. -/
def bdryTangentialArray (Ω : Domain d) (φ : Field d m) (x : Point d) :
    Vec (NeumannIndex d m) :=
  vec fun (i, j, α) => (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α

/-- PROOF §§6.2 and 6.4. The leading array of tangential derivatives after expansion. -/
def bdryTangentialCorrected (Ω : Domain d) (U : Corrector d m)
    (φ₀ : Field d m) : Point d → Vec (NeumannIndex d m) :=
  bdryApply (fun k β => bdryTangentialArray Ω (U k β)) (gradVec φ₀)

end BoundaryLayers
