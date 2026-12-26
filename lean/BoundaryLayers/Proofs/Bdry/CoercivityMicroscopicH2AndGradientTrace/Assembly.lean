/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.CoercivityMicroscopicH2AndGradientTrace.BdryExpansionEnergy
public import BoundaryLayers.Proofs.Bdry.CoercivityMicroscopicH2AndGradientTrace.BdryExpansionTrace
public import BoundaryLayers.Proofs.Bdry.CoercivityMicroscopicH2AndGradientTrace.BdryTangentialTrace
public import BoundaryLayers.Statements.Bdry.Duality
public import BoundaryLayers.Statements.Bdry.Expansion
import BoundaryLayers.Proofs.Bdry.AffineCorrectorSolvabilityAndDirichletRemainder.Assembly
import BoundaryLayers.Proofs.Bdry.ExactResidualAndDifferentiatedLifting.Assembly
import BoundaryLayers.Proofs.Bdry.ExactResidualAndDifferentiatedLifting.BdryExpansionEquation
import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.Assembly
import BoundaryLayers.Proofs.Bdry.FluxTestBoundsForBothBoundaryConditions.Assembly
import BoundaryLayers.Proofs.Bdry.MicroscopicCapAndNeumannRemainder.Main
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.Assembly
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main

namespace BoundaryLayers

/-- The proof of `BdryExpansionEnergy` is assembled from the background theorems in
`BdryExpansionEnergy.of_inputs`. -/
public theorem BdryExpansionEnergy.proof : BdryExpansionEnergy.Stmt :=
  BdryExpansionEnergy.of_inputs BdryExpansionEquation.proof BdryResidualBounds.proof
    BdryDirichletFluxTest.proof BdryNeumannFluxTest.proof

/-- The proof of `BdryExpansionTrace` is assembled from the background theorems in
`BdryExpansionTrace.of_inputs`. -/
public theorem BdryExpansionTrace.proof : BdryExpansionTrace.Stmt :=
  BdryExpansionTrace.of_inputs BdryExpansionEquation.proof BdryResidualBounds.proof
    BdryDirichletFluxTest.proof BdryNeumannFluxTest.proof GlobalSmoothH2.proof DomainTrace.proof
    BdryDirichletRemainder.proof BdryNeumannRemainder.proof BdrySmoothGradient.proof

/-- The proof of `BdryTangentialTrace` is assembled from the background theorems in
`BdryTangentialTrace.of_inputs`. -/
public theorem BdryTangentialTrace.proof : BdryTangentialTrace.Stmt :=
  BdryTangentialTrace.of_inputs BdryExpansionEquation.proof BdryResidualBounds.proof
    BdryDirichletFluxTest.proof BdryNeumannFluxTest.proof GlobalSmoothH2.proof DomainTrace.proof
    BdryDirichletRemainder.proof BdryNeumannRemainder.proof BdrySmoothGradient.proof

end BoundaryLayers
