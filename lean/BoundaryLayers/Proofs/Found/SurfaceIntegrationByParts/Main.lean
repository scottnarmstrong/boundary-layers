/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.SurfaceGreen
import BoundaryLayers.Proofs.Found.SignedCollarCoordinates.Main

namespace BoundaryLayers

/-- Boundary integration by parts for the skew tangential fields of SZ16 L556–571. -/
public theorem TangentialGreen.proof : TangentialGreen.Stmt :=
  TangentialGreen.of_inputs SignedCollarCoordinates.proof

end BoundaryLayers
