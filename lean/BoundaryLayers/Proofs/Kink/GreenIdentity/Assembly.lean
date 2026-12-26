/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.GreenIdentity.Green
public import BoundaryLayers.Statements.Kink.Energy
import BoundaryLayers.Proofs.Kink.CompactCylinderIntegration.CompactGreen
import BoundaryLayers.Proofs.Kink.CutoffRetainingTrace.TraceApprox

namespace BoundaryLayers

/-- The proof of `KinkGreen` is assembled from the background theorems in `KinkGreen.of_inputs`. -/
public theorem KinkGreen.proof : KinkGreen.Stmt :=
  KinkGreen.of_inputs KinkCompactGreen.proof KinkTraceApprox.proof

end BoundaryLayers
