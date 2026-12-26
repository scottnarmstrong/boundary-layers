/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.SmoothRepresentative
import BoundaryLayers.Proofs.Lift.VariationalTests.Assembly

namespace BoundaryLayers

/-- The proof of `LiftDirichletTraceContinuous` is assembled from the background theorems in
`LiftDirichletTraceContinuous.of_inputs`. -/
public theorem LiftDirichletTraceContinuous.proof : LiftDirichletTraceContinuous.Stmt :=
  LiftDirichletTraceContinuous.of_inputs LiftHomogeneousEnergy.proof LiftSmoothExtension.proof
    LiftForcedUnique.proof

end BoundaryLayers
