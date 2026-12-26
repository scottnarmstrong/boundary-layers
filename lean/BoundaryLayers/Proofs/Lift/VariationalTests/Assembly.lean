/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests
public import BoundaryLayers.Statements.Lift.Recover
import BoundaryLayers.Proofs.Lift.EnergyCore.Main

namespace BoundaryLayers

/-- The proof of `LiftForcedUnique` is assembled from the background theorems in
`LiftForcedUnique.of_inputs`. -/
public theorem LiftForcedUnique.proof : LiftForcedUnique.Stmt :=
  LiftForcedUnique.of_inputs LiftEnergySolve.proof

end BoundaryLayers
