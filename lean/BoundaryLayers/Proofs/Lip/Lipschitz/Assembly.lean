/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.Lipschitz.Patch
public import BoundaryLayers.Statements.Lip.Iteration
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
import BoundaryLayers.Proofs.Lip.Excess.Assembly

namespace BoundaryLayers

/-- The proof of `LipPatchLipschitz` is assembled from the background theorems in
`LipPatchLipschitz.of_inputs`. -/
public theorem LipPatchLipschitz.proof : LipPatchLipschitz.Stmt :=
  LipPatchLipschitz.of_inputs LipCenteredOscillation.proof LipCoefficientRescale.proof
    LocalSmoothEstimate.proof

end BoundaryLayers
