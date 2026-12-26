/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.FluxTestBoundsForBothBoundaryConditions.BdryDirichletFluxTest
public import BoundaryLayers.Proofs.Bdry.FluxTestBoundsForBothBoundaryConditions.BdryNeumannFluxTest
public import BoundaryLayers.Statements.Bdry.Expansion
import BoundaryLayers.Proofs.Bdry.AffineCorrectorSolvabilityAndDirichletRemainder.Assembly
import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.Main
import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.BdryWholeH1Approx
import BoundaryLayers.Proofs.Bdry.UniformPotentialBoundWithTheTrueSurfaceTerm.Assembly
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.StripBoundsAndReflection.Main

namespace BoundaryLayers

/-- The proof of `BdryDirichletFluxTest` is assembled from the background theorems in
`BdryDirichletFluxTest.of_inputs`. -/
public theorem BdryDirichletFluxTest.proof : BdryDirichletFluxTest.Stmt :=
  BdryDirichletFluxTest.of_inputs BdryDirichletRemainder.proof DomainHardy.proof

/-- The proof of `BdryNeumannFluxTest` is assembled from the background theorems in
`BdryNeumannFluxTest.of_inputs`. -/
public theorem BdryNeumannFluxTest.proof : BdryNeumannFluxTest.Stmt :=
  BdryNeumannFluxTest.of_inputs ConvexMeanPoincare.proof SmoothH1Extend.proof
    BdryWholeH1Approx.proof BdrySkewIdentity.proof BdryPotentialBound.proof

end BoundaryLayers
