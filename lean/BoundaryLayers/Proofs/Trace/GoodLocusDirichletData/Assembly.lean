/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.GoodLocusDirichletData.DataDirichlet
public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Trace.AveragedL2PhasePairing.PhasePair
import BoundaryLayers.Proofs.Trace.DirichletL2PhaseKernel.Assembly

namespace BoundaryLayers

/-- The proof of `TraceDirichletDataPairs` is assembled from the background theorems in
`TraceDirichletDataPairs.of_inputs`. -/
public theorem TraceDirichletDataPairs.proof : TraceDirichletDataPairs.Stmt :=
  TraceDirichletDataPairs.of_inputs TraceDirichletKernel.proof TracePhasePair.proof

end BoundaryLayers
