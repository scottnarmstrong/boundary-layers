/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.WeakNeumann.RateWeakNeumannSolve
public import BoundaryLayers.Proofs.Rate.WeakNeumann.RateWeakNeumannUnique
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main

namespace BoundaryLayers

/-- The normalized weak Neumann solution with the tangential load of SZ16 L146–164.
The energy formulation uses the compatible Neumann problem of SLN L611–636. -/
public theorem RateWeakNeumannSolve.proof : RateWeakNeumannSolve.Stmt :=
  RateWeakNeumannSolve.of_inputs SurfaceGreen.proof TangentialGreen.proof

end BoundaryLayers
