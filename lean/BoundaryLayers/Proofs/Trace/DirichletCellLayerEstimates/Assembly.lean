/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.DirichletCellLayerEstimates.CellDirichlet
public import BoundaryLayers.Statements.Trace.Layers
import BoundaryLayers.Proofs.Trace.LayerDirichlet.Assembly

namespace BoundaryLayers

/-- The proof of `TraceCellDirichlet` is assembled from the background theorems in
`TraceCellDirichlet.of_inputs`. -/
public theorem TraceCellDirichlet.proof : TraceCellDirichlet.Stmt :=
  TraceCellDirichlet.of_inputs TraceDirichletLipschitz.proof

end BoundaryLayers
