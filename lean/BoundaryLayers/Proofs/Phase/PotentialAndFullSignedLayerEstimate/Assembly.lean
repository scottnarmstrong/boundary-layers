/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.PotentialAndFullSignedLayerEstimate.BoundedPotential
public import BoundaryLayers.Proofs.Phase.PotentialAndFullSignedLayerEstimate.LayerEstimates
public import BoundaryLayers.Statements.Phase.Bounds
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.Assembly
import BoundaryLayers.Proofs.Phase.SmallModeTraceBounds.Assembly
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts
import BoundaryLayers.Proofs.Phase.WeightedUniformDepthL1.Assembly

namespace BoundaryLayers

/-- The proof of `PhaseBoundedPotential` is assembled from the background theorems in
`PhaseBoundedPotential.of_inputs`. -/
public theorem PhaseBoundedPotential.proof : PhaseBoundedPotential.Stmt :=
  PhaseBoundedPotential.of_inputs PhaseMovingCalculus.proof PhaseSpectrumParseval.proof

/-- The proof of `PhaseLayerEstimates` is assembled from the background theorems in
`PhaseLayerEstimates.of_inputs`. -/
public theorem PhaseLayerEstimates.proof : PhaseLayerEstimates.Stmt :=
  PhaseLayerEstimates.of_inputs PhaseGradientL1.proof PhaseTraceModes.proof
    PhaseWeightedEnergy.proof PhaseSpectrumParseval.proof PhaseWeightFacts.proof
    PhaseMovingCalculus.proof

end BoundaryLayers
