/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.ExactGraphIdentityAndPlanarFactors.BdryFlatDirichletFactor
public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus

namespace BoundaryLayers

/-- The proof of `BdryFlatDirichletFactor` is assembled from the background theorems in
`BdryFlatDirichletFactor.of_inputs`. -/
public theorem BdryFlatDirichletFactor.proof : BdryFlatDirichletFactor.Stmt :=
  BdryFlatDirichletFactor.of_inputs LiftLeafCalculus.proof

end BoundaryLayers
