/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.NeumannCellLayerEstimates.CellNeumann
public import BoundaryLayers.Statements.Trace.Layers
import BoundaryLayers.Proofs.Trace.LayerNeumann.Assembly

namespace BoundaryLayers

/-- The proof of `TraceCellNeumann` is assembled from the background theorems in
`TraceCellNeumann.of_inputs`. -/
public theorem TraceCellNeumann.proof : TraceCellNeumann.Stmt :=
  TraceCellNeumann.of_inputs TraceNeumannLipschitz.proof

end BoundaryLayers
