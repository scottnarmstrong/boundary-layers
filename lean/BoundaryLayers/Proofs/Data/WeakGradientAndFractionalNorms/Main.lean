/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.WeakGradientAndFractionalNorms.Fractional
import BoundaryLayers.Proofs.Data.WeakGradientAndFractionalNorms.WeakGradient
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.SurfaceGreen

namespace BoundaryLayers

/-- Close the weak tangential gradient using surface integration by parts.
SZ17 L279–283 and L1140–1154. -/
public theorem DataWeakFromSmooth.proof : DataWeakFromSmooth.Stmt :=
  DataWeakFromSmooth.of_inputs SurfaceGreen.proof

end BoundaryLayers
