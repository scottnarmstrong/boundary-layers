/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.DirichletReduction.Main
public import BoundaryLayers.Statements.Kink.Reduction
import BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig
import BoundaryLayers.Proofs.Kink.ProjectedGeometryAndNormalBlock.RhoNormalBlock

namespace BoundaryLayers

/-- The proof of `KinkDirichletReduction` is assembled from the background theorems in
`KinkDirichletReduction.of_inputs`. -/
public theorem KinkDirichletReduction.proof : KinkDirichletReduction.Stmt :=
  KinkDirichletReduction.of_inputs KinkRho.proof KinkNormalBlock.proof KinkCoefficient.proof
    KinkTrigAverage.proof

end BoundaryLayers
