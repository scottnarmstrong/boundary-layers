/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.Multiplier
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

/-! NOTE §§5, 6, signed Fourier multiplier estimate. -/

namespace BoundaryLayers

public theorem PhaseMultiplier.proof : PhaseMultiplier.Stmt :=
  PhaseMultiplier.of_inputs PhaseSpectrumParseval.proof

end BoundaryLayers
