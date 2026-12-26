/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.BdryDirichletDualityError
public import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.BdryNeumannDualityError
public import BoundaryLayers.Statements.Bdry.Duality
import BoundaryLayers.Proofs.Bdry.BoundaryGreenIdentitiesAndSurfaceProjection.BdryDirichletDuality
import BoundaryLayers.Proofs.Bdry.BoundaryGreenIdentitiesAndSurfaceProjection.Main
import BoundaryLayers.Proofs.Bdry.CoercivityMicroscopicH2AndGradientTrace.Assembly
import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.Assembly
import BoundaryLayers.Proofs.Lip.FixedRate.Assembly

namespace BoundaryLayers

/-- The proof of `BdryDirichletDualityError` is assembled from the background theorems in
`BdryDirichletDualityError.of_inputs`. -/
public theorem BdryDirichletDualityError.proof : BdryDirichletDualityError.Stmt :=
  BdryDirichletDualityError.of_inputs BdrySmoothGradient.proof BdryExpansionTrace.proof
    BdryDirichletDuality.proof

/-- The proof of `BdryNeumannDualityError` is assembled from the background theorems in
`BdryNeumannDualityError.of_inputs`. -/
public theorem BdryNeumannDualityError.proof : BdryNeumannDualityError.Stmt :=
  BdryNeumannDualityError.of_inputs BdryTangentialTrace.proof BdryNeumannDuality.proof
    LipFixedSmoothRate.proof

end BoundaryLayers
