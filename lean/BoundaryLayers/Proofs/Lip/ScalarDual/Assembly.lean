/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.ScalarDual.Adjoint
public import BoundaryLayers.Proofs.Lip.ScalarDual.Weak
public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Statements.Lip.Dual
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.Assembly
import BoundaryLayers.Proofs.Lip.DipoleGradient.Assembly
import BoundaryLayers.Proofs.Lip.DipoleValue.ScalarAnchor
import BoundaryLayers.Proofs.Lip.SmoothDipole.Assembly
import BoundaryLayers.Proofs.Rate.LimitDuality.Assembly

namespace BoundaryLayers

/-- The proof of `LipScalarOffGradient` is assembled from the background theorems in
`LipScalarOffGradient.of_inputs`. -/
public theorem LipScalarOffGradient.proof : LipScalarOffGradient.Stmt :=
  LipScalarOffGradient.of_inputs LipSmoothDipole.proof LipOffRepresentative.proof

/-- The proof of `LipWeakNeumannLog` is assembled from the background theorems in
`LipWeakNeumannLog.of_inputs`. -/
public theorem LipWeakNeumannLog.proof : LipWeakNeumannLog.Stmt :=
  LipWeakNeumannLog.of_inputs LipSmoothDipole.proof LipOffRepresentative.proof
    WeakPatchSmooth.proof LipScalarDecayToAnchor.proof RateWeakLimitPairing.proof

end BoundaryLayers
