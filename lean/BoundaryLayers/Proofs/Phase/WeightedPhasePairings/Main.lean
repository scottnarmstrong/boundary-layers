/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.WeightedPhasePairings.ModulatedPair
public import BoundaryLayers.Proofs.Phase.WeightedPhasePairings.SlicePair
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

/-! Weighted Fourier pairings, NOTE §§4, 6 and AKMP L444–468. -/

namespace BoundaryLayers

public theorem PhaseSlicePair.proof : PhaseSlicePair.Stmt :=
  PhaseSlicePair.of_inputs PhaseSpectrumParseval.proof

end BoundaryLayers
