/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Cone.Differences
public import BoundaryLayers.Proofs.Regularity.ConeSpaces.Besov
public import BoundaryLayers.Proofs.Regularity.ConeSpaces.Weak

/-! The weak derivatives of one cone. -/

public section

namespace BoundaryLayers

theorem RegConeWeak.proof : RegConeWeak.Stmt :=
  RegConeWeak.of_inputs RegConeDerivatives.proof

end BoundaryLayers
