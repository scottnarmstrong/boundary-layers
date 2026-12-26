/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSizes
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `PhaseInputSizes` is assembled from the background theorems in
`PhaseInputSizes.of_inputs`. -/
public theorem PhaseInputSizes.proof : PhaseInputSizes.Stmt :=
  PhaseInputSizes.of_inputs PhaseSpectrumParseval.proof

end BoundaryLayers
