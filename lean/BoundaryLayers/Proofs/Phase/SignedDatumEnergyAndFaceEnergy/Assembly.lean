/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.FaceEnergy
public import BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.WeightedEnergy
public import BoundaryLayers.Statements.Phase.Weights
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.Assembly
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.Main
import BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.Assembly
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.TangentFourier
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `PhaseWeightedEnergy` is assembled from the background theorems in
`PhaseWeightedEnergy.of_inputs`. -/
public theorem PhaseWeightedEnergy.proof : PhaseWeightedEnergy.Stmt :=
  PhaseWeightedEnergy.of_inputs PhaseEnergyCore.proof PhaseTangentFourier.proof
    PhaseSpectrumParseval.proof

/-- The proof of `PhaseFaceEnergy` is assembled from the background theorems in
`PhaseFaceEnergy.of_inputs`. -/
public theorem PhaseFaceEnergy.proof : PhaseFaceEnergy.Stmt :=
  PhaseFaceEnergy.of_inputs PhaseMovingCalculus.proof PhaseMultiplier.proof
    PhaseSpectrumParseval.proof PhaseInputSizes.proof

end BoundaryLayers
