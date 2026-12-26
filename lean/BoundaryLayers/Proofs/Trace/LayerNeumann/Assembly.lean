/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Trace.LayerNeumann.NeumannLimit
public import BoundaryLayers.Statements.Trace.Layers
import BoundaryLayers.Proofs.Phase.ComparisonOfTwoNormals.Assembly
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `TraceNeumannLipschitz` is assembled from the background theorems in
`TraceNeumannLipschitz.of_inputs`. -/
public theorem TraceNeumannLipschitz.proof : TraceNeumannLipschitz.Stmt :=
  TraceNeumannLipschitz.of_inputs PhaseNeumannPair.proof PhaseSpectrumParseval.proof

end BoundaryLayers
