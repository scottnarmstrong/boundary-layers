/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.BoundaryGreenIdentitiesAndSurfaceProjection.BdryDirichletDuality
public import BoundaryLayers.Proofs.Bdry.BoundaryGreenIdentitiesAndSurfaceProjection.BdryNeumannDuality
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main

namespace BoundaryLayers

/-- Neumann duality with the surface-centered adjoint trace. SZ16 L549–582. -/
public theorem BdryNeumannDuality.proof : BdryNeumannDuality.Stmt :=
  BdryNeumannDuality.of_inputs TangentialGreen.proof

end BoundaryLayers
