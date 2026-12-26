/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.HigherIdentity.RateHigherSplit
public import BoundaryLayers.Statements.Rate.HigherResidual
import BoundaryLayers.Proofs.Rate.Classical.Assembly

namespace BoundaryLayers

/-- The proof of `RateHigherSplit` is assembled from the background theorems in
`RateHigherSplit.of_inputs`. -/
public theorem RateHigherSplit.proof : RateHigherSplit.Stmt :=
  RateHigherSplit.of_inputs RateClassicalNeumann.proof

end BoundaryLayers
