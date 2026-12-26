/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.PhysicalDuality.Dirichlet
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
import BoundaryLayers.Proofs.Lip.DirichletDual.Assembly
import BoundaryLayers.Proofs.Lip.Lipschitz.Assembly

namespace BoundaryLayers

/-- The proof of `LiftDirichletValue` is assembled from the background theorems in
`LiftDirichletValue.of_inputs`. -/
public theorem LiftDirichletValue.proof : LiftDirichletValue.Stmt :=
  LiftDirichletValue.of_inputs LiftLeafCalculus.proof LiftGradSlab.proof
    LipDirichletOffSource.proof

/-- The proof of `LiftDirichletGradient` is assembled from the background theorems in
`LiftDirichletGradient.of_inputs`. -/
public theorem LiftDirichletGradient.proof : LiftDirichletGradient.Stmt :=
  LiftDirichletGradient.of_inputs LiftLeafCalculus.proof LiftGradSlab.proof
    LipDirichletOffSource.proof LipPatchLipschitz.proof LiftHomogeneousEnergy.proof

end BoundaryLayers
