/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.NeumannL2PhaseKernel.NeumannKernel
public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Trace.NeumannCellLayerEstimates.Assembly

namespace BoundaryLayers

/-- The proof of `TraceNeumannKernel` is assembled from the background theorems in
`TraceNeumannKernel.of_inputs`. -/
public theorem TraceNeumannKernel.proof : TraceNeumannKernel.Stmt :=
  TraceNeumannKernel.of_inputs TraceCellNeumann.proof

end BoundaryLayers
