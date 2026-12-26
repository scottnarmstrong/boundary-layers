/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.DirichletL2PhaseKernel.DirichletKernel
public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Trace.DirichletCellLayerEstimates.Assembly
import BoundaryLayers.Proofs.Trace.DirichletMultiplierFluxIdentity.DirichletFlux

namespace BoundaryLayers

/-- The proof of `TraceDirichletKernel` is assembled from the background theorems in
`TraceDirichletKernel.of_inputs`. -/
public theorem TraceDirichletKernel.proof : TraceDirichletKernel.Stmt :=
  TraceDirichletKernel.of_inputs TraceCellDirichlet.proof TraceDirichletFluxIdentity.proof

end BoundaryLayers
