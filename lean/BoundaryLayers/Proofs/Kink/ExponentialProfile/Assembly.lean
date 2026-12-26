/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.ExponentialProfile.Extension
public import BoundaryLayers.Statements.Kink.Profiles
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig

namespace BoundaryLayers

/-- The proof of `KinkExtension` is assembled from the background theorems in
`KinkExtension.of_inputs`. -/
public theorem KinkExtension.proof : KinkExtension.Stmt :=
  KinkExtension.of_inputs KinkCoordinateAverage.proof

end BoundaryLayers
