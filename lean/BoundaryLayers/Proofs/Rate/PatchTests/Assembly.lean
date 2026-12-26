/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.PatchTests.RatePatchTests
public import BoundaryLayers.Statements.Rate.PatchTests
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.Assembly
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly

namespace BoundaryLayers

/-- The proof of `RatePatchTests` is assembled from the background theorems in
`RatePatchTests.of_inputs`. -/
public theorem RatePatchTests.proof : RatePatchTests.Stmt :=
  RatePatchTests.of_inputs GlobalSmoothH2.proof LocalSmoothEstimate.proof

end BoundaryLayers
