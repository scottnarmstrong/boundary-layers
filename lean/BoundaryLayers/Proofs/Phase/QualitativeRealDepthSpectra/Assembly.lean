/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.QualitativeRealDepthSpectra.DepthSpectra
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.Assembly
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `PhaseDepthSpectra` is assembled from the background theorems in
`PhaseDepthSpectra.of_inputs`. -/
public theorem PhaseDepthSpectra.proof : PhaseDepthSpectra.Stmt :=
  PhaseDepthSpectra.of_inputs PhaseSpectrumParseval.proof PhaseMovingCalculus.proof
    PhaseInputSizes.proof

end BoundaryLayers
