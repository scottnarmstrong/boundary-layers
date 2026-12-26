/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.DipoleGradient.Gradient
public import BoundaryLayers.Proofs.Lip.DipoleGradient.Representative
public import BoundaryLayers.Statements.Lip.Dual
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.Assembly
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
import BoundaryLayers.Proofs.Lip.Lipschitz.Assembly

namespace BoundaryLayers

/-- The proof of `LipOffRepresentative` is assembled from the background theorems in
`LipOffRepresentative.of_inputs`. -/
public theorem LipOffRepresentative.proof : LipOffRepresentative.Stmt :=
  LipOffRepresentative.of_inputs WeakPatchSmooth.proof

/-- The proof of `LipDipoleGradient` is assembled from the background theorems in
`LipDipoleGradient.of_inputs`. -/
public theorem LipDipoleGradient.proof : LipDipoleGradient.Stmt :=
  LipDipoleGradient.of_inputs LipPatchLipschitz.proof WeakPatchSmooth.proof
    LipCoefficientRescale.proof

end BoundaryLayers
