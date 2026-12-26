/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.ExactResidualAndDifferentiatedLifting.BdryResidualBounds
public import BoundaryLayers.Statements.Bdry.Expansion
import BoundaryLayers.Proofs.Bdry.AffineCorrectorSolvabilityAndDirichletRemainder.Assembly
import BoundaryLayers.Proofs.Bdry.MicroscopicCapAndNeumannRemainder.Main
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.Assembly

namespace BoundaryLayers

/-- The proof of `BdryResidualBounds` is assembled from the background theorems in
`BdryResidualBounds.of_inputs`. -/
public theorem BdryResidualBounds.proof : BdryResidualBounds.Stmt :=
  BdryResidualBounds.of_inputs BdryDirichletRemainder.proof BdryNeumannRemainder.proof
    GlobalSmoothH2.proof

end BoundaryLayers
