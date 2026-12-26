/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.HigherEnergy.RateHigherFixedFlux
public import BoundaryLayers.Statements.Rate.HigherExpansion
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lip.FixedRate.Assembly
import BoundaryLayers.Proofs.Rate.Classical.Assembly

namespace BoundaryLayers

/-- The proof of `RateHigherFixedFlux` is assembled from the background theorems in
`RateHigherFixedFlux.of_inputs`. -/
public theorem RateHigherFixedFlux.proof : RateHigherFixedFlux.Stmt :=
  RateHigherFixedFlux.of_inputs LipFixedSmoothRate.proof RateClassicalNeumann.proof
    SmoothEnergySolution.proof

end BoundaryLayers
