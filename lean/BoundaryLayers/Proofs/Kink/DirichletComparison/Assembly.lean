/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.DirichletComparison.DirichletLayer
public import BoundaryLayers.Statements.Kink.LayerBounds
import BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig
import BoundaryLayers.Proofs.Kink.ExponentialProfile.Assembly
import BoundaryLayers.Proofs.Kink.GreenIdentity.Assembly
import BoundaryLayers.Proofs.Kink.LaplaceModes.Assembly
import BoundaryLayers.Proofs.Kink.ScalarEnergyInequalities.EnergyAlgebra

namespace BoundaryLayers

/-- The proof of `KinkDirichletLayer` is assembled from the background theorems in
`KinkDirichletLayer.of_inputs`. -/
public theorem KinkDirichletLayer.proof : KinkDirichletLayer.Stmt :=
  KinkDirichletLayer.of_inputs KinkGreen.proof KinkEnergyAlgebra.proof
    KinkEnergyPerturbation.proof KinkHarmonicModes.proof KinkCoefficient.proof KinkExtension.proof
    KinkCoordinateAverage.proof

end BoundaryLayers
