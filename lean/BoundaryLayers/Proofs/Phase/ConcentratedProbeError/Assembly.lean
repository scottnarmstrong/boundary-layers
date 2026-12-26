/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.ConcentratedProbeError.ProbeError
public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Phase.QualitativeRealDepthSpectra.Assembly
import BoundaryLayers.Proofs.Phase.SkewTwoScalePairingIdentity.Assembly
import BoundaryLayers.Proofs.Phase.WeightedPhasePairings.ModulatedPair

namespace BoundaryLayers

/-- The proof of `PhaseProbeError` is assembled from the background theorems in
`PhaseProbeError.of_inputs`. -/
public theorem PhaseProbeError.proof : PhaseProbeError.Stmt :=
  PhaseProbeError.of_inputs PhaseProbeIdentity.proof PhaseModulatedPair.proof
    PhaseDepthSpectra.proof

end BoundaryLayers
