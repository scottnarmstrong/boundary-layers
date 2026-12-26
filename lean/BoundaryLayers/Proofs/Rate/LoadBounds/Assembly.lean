/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.LoadBounds.RateCenteredLoads
public import BoundaryLayers.Proofs.Rate.LoadBounds.RateDirichletSup
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main
import BoundaryLayers.Proofs.Lift.PhysicalDuality.Assembly
import BoundaryLayers.Proofs.Lip.DirichletDual.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Rate.LimitDuality.Assembly

namespace BoundaryLayers

/-- The proof of `RateCenteredLoads` is assembled from the background theorems in
`RateCenteredLoads.of_inputs`. -/
public theorem RateCenteredLoads.proof : RateCenteredLoads.Stmt :=
  RateCenteredLoads.of_inputs TangentialGreen.proof

/-- The proof of `RateDirichletSup` is assembled from the background theorems in
`RateDirichletSup.of_inputs`. -/
public theorem RateDirichletSup.proof : RateDirichletSup.Stmt :=
  RateDirichletSup.of_inputs RateBoundedDirichlet.proof LipDirichletBoundary.proof
    CellNormalInverse.proof LiftDirichletGradient.proof RateCoefficientFinite.proof

end BoundaryLayers
