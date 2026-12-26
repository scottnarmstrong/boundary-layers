/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.AverageNeumann.RateAverageNeumann
public import BoundaryLayers.Proofs.Rate.AverageNeumann.RateAverageZeroOrder
public import BoundaryLayers.Statements.Rate.BoundaryAverage
import BoundaryLayers.Proofs.Bdry.ExactGraphIdentityAndPlanarFactors.BdryFlatNeumannFactor
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.Assembly
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Assembly
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Rate.PatchTests.Assembly

namespace BoundaryLayers

/-- The proof of `RateAverageNeumann` is assembled from the background theorems in
`RateAverageNeumann.of_inputs`. -/
public theorem RateAverageNeumann.proof : RateAverageNeumann.Stmt :=
  RateAverageNeumann.of_inputs RateCoefficientFinite.proof RatePatchTests.proof
    LiftLeafCalculus.proof LiftGradSlab.proof LiftHomogeneousEnergy.proof
    LiftNeumannGradient.proof BdryCompareNeumann.proof BdryFlatNeumannFactor.proof

/-- The proof of `RateAverageZeroOrder` is assembled from the background theorems in
`RateAverageZeroOrder.of_inputs`. -/
public theorem RateAverageZeroOrder.proof : RateAverageZeroOrder.Stmt :=
  RateAverageZeroOrder.of_inputs RatePatchTests.proof

end BoundaryLayers
