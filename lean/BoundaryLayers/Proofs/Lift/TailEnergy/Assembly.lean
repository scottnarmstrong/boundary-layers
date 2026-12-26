/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.TailEnergy.SlabAux
public import BoundaryLayers.Proofs.Lift.TailEnergy.TailEnergy
public import BoundaryLayers.Statements.Lift.Decay
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus

namespace BoundaryLayers

/-- The proof of `LiftTailEnergy` is assembled from the background theorems in
`LiftTailEnergy.of_inputs`. -/
public theorem LiftTailEnergy.proof : LiftTailEnergy.Stmt :=
  LiftTailEnergy.of_inputs LiftGradSlab.proof

/-- The proof of `LiftSlabInterpolation` is assembled from the background theorems in
`LiftSlabInterpolation.of_inputs`. -/
public theorem LiftSlabInterpolation.proof : LiftSlabInterpolation.Stmt :=
  LiftSlabInterpolation.of_inputs LiftGradSlab.proof

end BoundaryLayers
