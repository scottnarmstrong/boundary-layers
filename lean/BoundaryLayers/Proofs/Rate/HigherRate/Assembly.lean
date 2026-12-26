/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.HigherRate.RateHigherExpansion
public import BoundaryLayers.Statements.Rate.HigherExpansion
import BoundaryLayers.Proofs.Data.RegularityOfTheData.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes
import BoundaryLayers.Proofs.Rate.Classical.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Rate.FirstOrderRate.Assembly
import BoundaryLayers.Proofs.Rate.HigherEnergy.Assembly
import BoundaryLayers.Proofs.Rate.HigherEnergy.RateHigherLastFluxError
import BoundaryLayers.Proofs.Rate.HigherEnergy.RateHigherOscFluxError
import BoundaryLayers.Proofs.Rate.HigherIdentity.Assembly
import BoundaryLayers.Proofs.Rate.HigherIdentity.RateHigherMean
import BoundaryLayers.Proofs.Rate.LoadBounds.Assembly

namespace BoundaryLayers

/-- The proof of `RateHigherExpansion` is assembled from the background theorems in
`RateHigherExpansion.of_inputs`. -/
public theorem RateHigherExpansion.proof : RateHigherExpansion.Stmt :=
  RateHigherExpansion.of_inputs RateNeumannL2.proof RateHigherSplit.proof RateHigherMean.proof
    RateHigherFixedFlux.proof RateHigherOscFluxError.proof RateHigherLastFluxError.proof
    DataExists.proof DataInputSizes.proof DataQuantitativeSobolev.proof
    RateCoefficientFinite.proof RateClassicalNeumann.proof RateCenteredLoads.proof

end BoundaryLayers
