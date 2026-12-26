/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.NeumannBoundary.Data
public import BoundaryLayers.Statements.Lip.Boundary
import BoundaryLayers.Proofs.Lip.SmoothDipole.Assembly

namespace BoundaryLayers

/-- The proof of `LipNeumannBoundary` is assembled from the background theorems in
`LipNeumannBoundary.of_inputs`. -/
public theorem LipNeumannBoundary.proof : LipNeumannBoundary.Stmt :=
  LipNeumannBoundary.of_inputs LipSmoothDipole.proof

end BoundaryLayers
