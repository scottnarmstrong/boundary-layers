/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.NeumannComparison.Main
public import BoundaryLayers.Statements.Kink.LayerBounds
import BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig
import BoundaryLayers.Proofs.Kink.GreenIdentity.Assembly
import BoundaryLayers.Proofs.Kink.LaplaceModes.Assembly
import BoundaryLayers.Proofs.Kink.ScalarEnergyInequalities.EnergyAlgebra

namespace BoundaryLayers

/-- The proof of `KinkNeumannLayer` is assembled from the background theorems in
`KinkNeumannLayer.of_inputs`. -/
public theorem KinkNeumannLayer.proof : KinkNeumannLayer.Stmt :=
  KinkNeumannLayer.of_inputs KinkGreen.proof KinkEnergyAlgebra.proof KinkHarmonicModes.proof
    KinkCoefficient.proof KinkTrigAverage.proof

end BoundaryLayers
