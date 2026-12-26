/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.BdryCompareNeumann
public import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.BdryNeumannInteriorComparison
public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Bdry.ExactGraphIdentityAndPlanarFactors.BdryGraphFlux
import BoundaryLayers.Proofs.Bdry.MicroscopicCapAndNeumannRemainder.Main
import BoundaryLayers.Proofs.Lip.SmoothDipole.Assembly

namespace BoundaryLayers

/-- The proof of `BdryNeumannInteriorComparison` is assembled from the background theorems in
`BdryNeumannInteriorComparison.of_inputs`. -/
public theorem BdryNeumannInteriorComparison.proof : BdryNeumannInteriorComparison.Stmt :=
  BdryNeumannInteriorComparison.of_inputs BdryGraphFlux.proof LipSmoothDipole.proof

/-- The proof of `BdryCompareNeumann` is assembled from the background theorems in
`BdryCompareNeumann.of_inputs`. -/
public theorem BdryCompareNeumann.proof : BdryCompareNeumann.Stmt :=
  BdryCompareNeumann.of_inputs BdryGraphFlux.proof LipSmoothDipole.proof BdryConormalCap.proof
    BdryNeumannRemainder.proof

end BoundaryLayers
