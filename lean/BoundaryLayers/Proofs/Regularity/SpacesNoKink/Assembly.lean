/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesNoKink.NoKink
public import BoundaryLayers.Proofs.Regularity.SpacesNoKink.Measure
public import BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak
import BoundaryLayers.Proofs.Regularity.SpacesBesov.Power
import BoundaryLayers.Proofs.Regularity.SpacesSobolev.Power
import BoundaryLayers.Proofs.Regularity.SpacesSobolev.Sum

/-! The bounds without kinks and the derivatives of order `d`, with the power and summation inputs supplied. -/

public section

namespace BoundaryLayers

theorem RegSpaceNoKink.proof : RegSpaceNoKink.Stmt :=
  RegSpaceNoKink.of_inputs RegPowerBesov.proof RegPowerSobolev.proof RegSobolevSum.proof

theorem RegSpaceMeasure.proof : RegSpaceMeasure.Stmt :=
  RegSpaceMeasure.of_inputs RegPowerSobolev.proof RegSobolevSum.proof

end BoundaryLayers
