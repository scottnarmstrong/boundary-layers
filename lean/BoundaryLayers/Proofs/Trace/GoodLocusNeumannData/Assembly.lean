/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.GoodLocusNeumannData.DataNeumann
public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Trace.AveragedL2PhasePairing.PhasePair
import BoundaryLayers.Proofs.Trace.NeumannL2PhaseKernel.Assembly

namespace BoundaryLayers

/-- The proof of `TraceNeumannDataPairs` is assembled from the background theorems in
`TraceNeumannDataPairs.of_inputs`. -/
public theorem TraceNeumannDataPairs.proof : TraceNeumannDataPairs.Stmt :=
  TraceNeumannDataPairs.of_inputs TraceNeumannKernel.proof TracePhasePair.proof
    TraceNeumannKernelFormula.proof

end BoundaryLayers
