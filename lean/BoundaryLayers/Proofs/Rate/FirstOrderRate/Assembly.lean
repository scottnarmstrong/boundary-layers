/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.FirstOrderRate.RateDirichletL2
public import BoundaryLayers.Proofs.Rate.FirstOrderRate.RateNeumannL2
public import BoundaryLayers.Statements.Rate.Convergence
import BoundaryLayers.Proofs.Bdry.AffineCorrectorSolvabilityAndDirichletRemainder.Assembly
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Assembly
import BoundaryLayers.Proofs.Data.RegularityOfTheData.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lip.NeumannBoundary.Assembly
import BoundaryLayers.Proofs.Lip.ScalarDual.Assembly
import BoundaryLayers.Proofs.Rate.AverageDirichlet.Assembly
import BoundaryLayers.Proofs.Rate.AverageNeumann.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Rate.LimitDuality.Assembly
import BoundaryLayers.Proofs.Rate.LoadBounds.Assembly

namespace BoundaryLayers

/-- The proof of `RateDirichletL2` is assembled from the background theorems in
`RateDirichletL2.of_inputs`. -/
public theorem RateDirichletL2.proof : RateDirichletL2.Stmt :=
  RateDirichletL2.of_inputs BoundedSmoothSolve.proof BdryCorrectorExists.proof
    BdryDirichletDualityError.proof RateAverageDirichlet.proof DataQuantitativeHolder.proof
    DataInputSizes.proof RateDirichletSup.proof

/-- The proof of `RateNeumannL2` is assembled from the background theorems in
`RateNeumannL2.of_inputs`. -/
public theorem RateNeumannL2.proof : RateNeumannL2.Stmt :=
  RateNeumannL2.of_inputs BoundedSmoothSolve.proof BdryCorrectorExists.proof
    BdryNeumannDualityError.proof RateAverageNeumann.proof RateAverageZeroOrder.proof
    DataQuantitativeHolder.proof DataInputSizes.proof DataNeumannTwoPoint.proof
    RateCoefficientFinite.proof RateCenteredLoads.proof LipNeumannBoundary.proof
    LipWeakNeumannLog.proof RateWeakLimitPairing.proof

end BoundaryLayers
