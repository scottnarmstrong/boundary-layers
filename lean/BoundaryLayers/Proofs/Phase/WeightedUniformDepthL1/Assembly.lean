/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.WeightedUniformDepthL1.GradientL1
public import BoundaryLayers.Statements.Phase.Bounds
import BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Phase.DyadicSummationAndAbstractDepthEstimate.Assembly
import BoundaryLayers.Proofs.Phase.ProjectedEquationsOfTheTransform.Assembly
import BoundaryLayers.Proofs.Phase.ProjectedSolutionBoundsAndIncrements.Assembly
import BoundaryLayers.Proofs.Phase.QualitativeRealDepthSpectra.Assembly
import BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.Assembly
import BoundaryLayers.Proofs.Phase.SmallModeTraceBounds.Assembly
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts

namespace BoundaryLayers

/-- The proof of `PhaseGradientL1` is assembled from the background theorems in
`PhaseGradientL1.of_inputs`. -/
public theorem PhaseGradientL1.proof : PhaseGradientL1.Stmt :=
  PhaseGradientL1.of_inputs PhaseWeightedOperator.proof PhaseWeightFacts.proof
    PhaseDepthSpectra.proof PhaseRealAxis.proof PhaseAxisBound.proof PhaseAxisL1.proof
    PhaseTraceModes.proof PhaseWeightedEnergy.proof

end BoundaryLayers
