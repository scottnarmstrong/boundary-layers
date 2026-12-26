/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.SmoothDipole.SmoothDipole
public import BoundaryLayers.Statements.Lip.Bridge
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.Assembly
import BoundaryLayers.Proofs.Lip.DipoleValue.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

namespace BoundaryLayers

/-- The proof of `LipSmoothDipole` is assembled from the background theorems in
`LipSmoothDipole.of_inputs`. -/
public theorem LipSmoothDipole.proof : LipSmoothDipole.Stmt :=
  LipSmoothDipole.of_inputs LipDipoleValue.proof WeakPatchSmooth.proof RateCoefficientFinite.proof

end BoundaryLayers
