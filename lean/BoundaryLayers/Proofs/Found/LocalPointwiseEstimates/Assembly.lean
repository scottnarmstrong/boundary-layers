/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.LocalEstimates
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.Main

namespace BoundaryLayers

/-- The proof of `LocalSmoothEstimate` is assembled from the background theorems in
`LocalSmoothEstimate.of_inputs`. -/
public theorem LocalSmoothEstimate.proof : LocalSmoothEstimate.Stmt :=
  LocalSmoothEstimate.of_inputs FlatHigherJet.proof

end BoundaryLayers
