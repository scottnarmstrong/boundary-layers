/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.AffineCorrectorSolvabilityAndDirichletRemainder.BdryCorrectorExists
public import BoundaryLayers.Proofs.Bdry.AffineCorrectorSolvabilityAndDirichletRemainder.BdryDirichletRemainder
public import BoundaryLayers.Statements.Bdry.Correctors
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lip.DirichletDual.Assembly

namespace BoundaryLayers

/-- The proof of `BdryCorrectorExists` is assembled from the background theorems in
`BdryCorrectorExists.of_inputs`. -/
public theorem BdryCorrectorExists.proof : BdryCorrectorExists.Stmt :=
  BdryCorrectorExists.of_inputs BoundedSmoothSolve.proof

/-- The proof of `BdryDirichletRemainder` is assembled from the background theorems in
`BdryDirichletRemainder.of_inputs`. -/
public theorem BdryDirichletRemainder.proof : BdryDirichletRemainder.Stmt :=
  BdryDirichletRemainder.of_inputs LipDirichletBoundary.proof LocalSmoothEstimate.proof

end BoundaryLayers
