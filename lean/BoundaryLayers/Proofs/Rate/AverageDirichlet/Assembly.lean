/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.AverageDirichlet.RateAverageDirichlet
public import BoundaryLayers.Statements.Rate.BoundaryAverage
import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.Main
import BoundaryLayers.Proofs.Bdry.ExactGraphIdentityAndPlanarFactors.Assembly
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
import BoundaryLayers.Proofs.Lift.PhysicalDuality.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Rate.PatchTests.Assembly

namespace BoundaryLayers

/-- The proof of `RateAverageDirichlet` is assembled from the background theorems in
`RateAverageDirichlet.of_inputs`. -/
public theorem RateAverageDirichlet.proof : RateAverageDirichlet.Stmt :=
  RateAverageDirichlet.of_inputs RateCoefficientFinite.proof RatePatchTests.proof
    LiftLeafCalculus.proof LiftGradSlab.proof LiftHomogeneousEnergy.proof LiftDirichletValue.proof
    BdryCompareDirichlet.proof BdryFlatDirichletFactor.proof

end BoundaryLayers
