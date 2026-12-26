/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.SmallModeTraceBounds.SmallMode
public import BoundaryLayers.Proofs.Phase.SmallModeTraceBounds.TraceModes
public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Phase.ConcentratedProbeError.Assembly
import BoundaryLayers.Proofs.Phase.ConstantOneModeAdjointProbes.Assembly
import BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.Assembly
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.TangentFourier
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `PhaseSmallMode` is assembled from the background theorems in
`PhaseSmallMode.of_inputs`. -/
public theorem PhaseSmallMode.proof : PhaseSmallMode.Stmt :=
  PhaseSmallMode.of_inputs PhaseProbeSolve.proof PhaseProbeError.proof

/-- The proof of `PhaseTraceModes` is assembled from the background theorems in
`PhaseTraceModes.of_inputs`. -/
public theorem PhaseTraceModes.proof : PhaseTraceModes.Stmt :=
  PhaseTraceModes.of_inputs PhaseProbeSolve.proof PhaseProbeError.proof PhaseWeightedEnergy.proof
    PhaseFaceEnergy.proof PhaseFaceJet.proof PhaseTangentFourier.proof PhaseSpectrumParseval.proof

end BoundaryLayers
