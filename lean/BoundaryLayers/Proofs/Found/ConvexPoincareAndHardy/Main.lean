/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Main

namespace BoundaryLayers

/-- Reference-domain Hardy estimate used in PROOF §5.1. The normal-ray estimate
is the finite-interval version of the Hardy step at AKMP L914–918. -/
public theorem DomainHardy.proof : DomainHardy.Stmt :=
  DomainHardy.of_inputs DomainCollar.proof

end BoundaryLayers
