/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.PowerWeight.PowerWeight
public import BoundaryLayers.Statements.Lift.Weight
import BoundaryLayers.Proofs.Lift.EnergyCore.Main
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.Recovery
import BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests
import BoundaryLayers.Proofs.Lip.Lipschitz.Assembly

namespace BoundaryLayers

/-- The proof of `LiftEnergyBlock` is assembled from the background theorems in
`LiftEnergyBlock.of_inputs`. -/
public theorem LiftEnergyBlock.proof : LiftEnergyBlock.Stmt :=
  LiftEnergyBlock.of_inputs LiftEnergySolve.proof LiftEnergyPhase.proof LiftEnergyNormal.proof
    LiftEnergySmooth.proof LiftEnergyStrong.proof LipPatchLipschitz.proof

/-- The proof of `LiftEnergyPower` is assembled from the background theorems in
`LiftEnergyPower.of_inputs`. -/
public theorem LiftEnergyPower.proof : LiftEnergyPower.Stmt :=
  LiftEnergyPower.of_inputs LiftEnergySolve.proof LiftEnergyPhase.proof LiftEnergyNormal.proof
    LiftEnergySmooth.proof LiftEnergyStrong.proof LipPatchLipschitz.proof

/-- The proof of `LiftPowerEstimate` is assembled from the background theorems in
`LiftPowerEstimate.of_inputs`. -/
public theorem LiftPowerEstimate.proof : LiftPowerEstimate.Stmt :=
  LiftPowerEstimate.of_inputs LiftEnergySolve.proof LiftEnergyPhase.proof LiftEnergyNormal.proof
    LiftEnergySmooth.proof LiftEnergyStrong.proof LipPatchLipschitz.proof
    LiftEnergyMembership.proof

end BoundaryLayers
