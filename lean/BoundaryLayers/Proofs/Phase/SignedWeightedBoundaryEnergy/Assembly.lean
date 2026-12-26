/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.EnergyCore
public import BoundaryLayers.Statements.Phase.Weights
import BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.ModalGreen
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.KernelAction
import BoundaryLayers.Proofs.Phase.QualitativeRealDepthSpectra.Assembly
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts

namespace BoundaryLayers

/-- The proof of `PhaseEnergyCore` is assembled from the background theorems in
`PhaseEnergyCore.of_inputs`. -/
public theorem PhaseEnergyCore.proof : PhaseEnergyCore.Stmt :=
  PhaseEnergyCore.of_inputs PhaseWeightedOperator.proof PhaseDepthSpectra.proof
    PhaseKernelAction.proof PhaseSpectrumParseval.proof PhaseWeightFacts.proof
    PhaseMovingCalculus.proof PhaseModalGreen.proof PhaseFaceJet.proof

end BoundaryLayers
