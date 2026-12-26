/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.ScaledHessian
public import BoundaryLayers.Statements.Found.Estimates
import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.HigherJets

namespace BoundaryLayers

/-- The proof of `LocalSmoothH2` is assembled from the background theorems in
`LocalSmoothH2.of_inputs`. -/
public theorem LocalSmoothH2.proof : LocalSmoothH2.Stmt :=
  LocalSmoothH2.of_inputs FlatNormalRecovery.proof

/-- The proof of `GlobalSmoothH2` is assembled from the background theorems in
`GlobalSmoothH2.of_inputs`. -/
public theorem GlobalSmoothH2.proof : GlobalSmoothH2.Stmt :=
  GlobalSmoothH2.of_inputs FlatNormalRecovery.proof

end BoundaryLayers
