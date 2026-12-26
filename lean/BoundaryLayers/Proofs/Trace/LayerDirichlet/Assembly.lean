/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.LayerDirichlet.DirichletLimit
public import BoundaryLayers.Statements.Trace.Layers
import BoundaryLayers.Proofs.Phase.ComparisonOfTwoNormals.Assembly
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `TraceDirichletLipschitz` is assembled from the background theorems in
`TraceDirichletLipschitz.of_inputs`. -/
public theorem TraceDirichletLipschitz.proof : TraceDirichletLipschitz.Stmt :=
  TraceDirichletLipschitz.of_inputs PhaseDirichletPair.proof PhaseSpectrumParseval.proof

end BoundaryLayers
