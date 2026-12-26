/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.TwoNormalGreenPairing.CrossPair
public import BoundaryLayers.Statements.Phase.Reciprocity
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.Main
import BoundaryLayers.Proofs.Phase.WeightedPhasePairings.Main
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `PhaseCrossPair` is assembled from the background theorems in
`PhaseCrossPair.of_inputs`. -/
public theorem PhaseCrossPair.proof : PhaseCrossPair.Stmt :=
  PhaseCrossPair.of_inputs PhaseSpectrumParseval.proof PhaseSlicePair.proof PhaseMultiplier.proof

end BoundaryLayers
