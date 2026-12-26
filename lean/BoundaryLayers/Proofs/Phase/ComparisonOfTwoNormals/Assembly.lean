/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.ComparisonOfTwoNormals.DirichletPair
public import BoundaryLayers.Proofs.Phase.ComparisonOfTwoNormals.NeumannPair
public import BoundaryLayers.Statements.Phase.Reciprocity
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.Assembly
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve
import BoundaryLayers.Proofs.Phase.PotentialAndFullSignedLayerEstimate.Assembly
import BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.Assembly
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Phase.TwoNormalGreenPairing.Assembly
import BoundaryLayers.Proofs.Phase.WeightedPhasePairings.Main
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

namespace BoundaryLayers

/-- The proof of `PhaseDirichletPair` is assembled from the background theorems in
`PhaseDirichletPair.of_inputs`. -/
public theorem PhaseDirichletPair.proof : PhaseDirichletPair.Stmt :=
  PhaseDirichletPair.of_inputs PhaseLayerEstimates.proof PhaseCrossPair.proof
    PhaseInputSizes.proof PhaseInputSolve.proof PhaseFaceJet.proof PhaseSpectrumParseval.proof
    PhaseFaceEnergy.proof

/-- The proof of `PhaseNeumannPair` is assembled from the background theorems in
`PhaseNeumannPair.of_inputs`. -/
public theorem PhaseNeumannPair.proof : PhaseNeumannPair.Stmt :=
  PhaseNeumannPair.of_inputs PhaseLayerEstimates.proof PhaseCrossPair.proof PhaseInputSizes.proof
    PhaseInputSolve.proof PhaseFaceJet.proof PhaseSpectrumParseval.proof PhaseSlicePair.proof

end BoundaryLayers
