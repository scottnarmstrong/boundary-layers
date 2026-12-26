/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.ForcedProfiles.ForcedProfiles
public import BoundaryLayers.Statements.Lift.Solve
import BoundaryLayers.Proofs.Lift.EnergyCore.Main
import BoundaryLayers.Proofs.Lift.Reconstruction.Main
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.Recovery
import BoundaryLayers.Proofs.Lift.VariationalTests.Assembly
import BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests

namespace BoundaryLayers

/-- The proof of `LiftForcedSolve` is assembled from the background theorems in
`LiftForcedSolve.of_inputs`. -/
public theorem LiftForcedSolve.proof : LiftForcedSolve.Stmt :=
  LiftForcedSolve.of_inputs LiftEnergySolve.proof LiftEnergyPhase.proof LiftEnergyNormal.proof
    LiftEnergySmooth.proof LiftGradientRecover.proof LiftEnergyStrong.proof

/-- The proof of `LiftConormalSolve` is assembled from the background theorems in
`LiftConormalSolve.of_inputs`. -/
public theorem LiftConormalSolve.proof : LiftConormalSolve.Stmt :=
  LiftConormalSolve.of_inputs LiftEnergySolve.proof LiftEnergyPhase.proof LiftEnergyNormal.proof
    LiftEnergySmooth.proof LiftGradientRecover.proof LiftEnergyStrong.proof

/-- The proof of `LiftHomogeneousEnergy` is assembled from the background theorems in
`LiftHomogeneousEnergy.of_inputs`. -/
public theorem LiftHomogeneousEnergy.proof : LiftHomogeneousEnergy.Stmt :=
  LiftHomogeneousEnergy.of_inputs LiftEnergySolve.proof LiftEnergyPhase.proof
    LiftEnergyNormal.proof LiftEnergySmooth.proof LiftGradientRecover.proof LiftEnergyStrong.proof
    LiftForcedUnique.proof

end BoundaryLayers
