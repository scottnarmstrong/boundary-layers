/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.BdrySmoothGradient
public import BoundaryLayers.Statements.Bdry.Expansion
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.Assembly
import BoundaryLayers.Proofs.Found.StripBoundsAndReflection.Main

namespace BoundaryLayers

/-- The proof of `BdrySmoothGradient` is assembled from the background theorems in
`BdrySmoothGradient.of_inputs`. -/
public theorem BdrySmoothGradient.proof : BdrySmoothGradient.Stmt :=
  BdrySmoothGradient.of_inputs GlobalSmoothH2.proof SmoothH1Extend.proof

end BoundaryLayers
