/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.StripBoundsAndReflection.StripExtension
import BoundaryLayers.Proofs.Found.SignedCollarCoordinates.Main

namespace BoundaryLayers

/-- The smooth-input extension used in SLN L2813–2816. -/
public theorem SmoothH1Extend.proof : SmoothH1Extend.Stmt :=
  SmoothH1Extend.of_inputs SignedCollarCoordinates.proof

end BoundaryLayers
