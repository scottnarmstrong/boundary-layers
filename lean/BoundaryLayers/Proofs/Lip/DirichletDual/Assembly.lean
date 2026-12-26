/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.DirichletDual.Adjoint
public import BoundaryLayers.Proofs.Lip.DirichletDual.Data
public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Statements.Lip.Dual
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lip.Lipschitz.Assembly

namespace BoundaryLayers

/-- The proof of `LipDirichletOffSource` is assembled from the background theorems in
`LipDirichletOffSource.of_inputs`. -/
public theorem LipDirichletOffSource.proof : LipDirichletOffSource.Stmt :=
  LipDirichletOffSource.of_inputs LipPatchLipschitz.proof SmoothEnergySolution.proof

/-- The proof of `LipDirichletBoundary` is assembled from the background theorems in
`LipDirichletBoundary.of_inputs`. -/
public theorem LipDirichletBoundary.proof : LipDirichletBoundary.Stmt :=
  LipDirichletBoundary.of_inputs LipPatchLipschitz.proof SmoothEnergySolution.proof

end BoundaryLayers
