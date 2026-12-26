/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.DipoleValue.Values
public import BoundaryLayers.Statements.Lip.Dual
import BoundaryLayers.Proofs.Lip.DipoleGradient.Assembly

namespace BoundaryLayers

/-- The proof of `LipDipoleValue` is assembled from the background theorems in
`LipDipoleValue.of_inputs`. -/
public theorem LipDipoleValue.proof : LipDipoleValue.Stmt :=
  LipDipoleValue.of_inputs LipDipoleGradient.proof

end BoundaryLayers
