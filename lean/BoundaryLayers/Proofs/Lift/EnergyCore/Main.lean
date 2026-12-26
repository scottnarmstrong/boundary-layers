/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import BoundaryLayers.Proofs.Lift.EnergyCore.Phase
import BoundaryLayers.Proofs.Lift.EnergyCore.NormalJets

/-! Projected energy and phase and depth regularity, SZ16 L883–901 and L956–1011. -/

namespace BoundaryLayers

public theorem LiftEnergySolve.proof : LiftEnergySolve.Stmt :=
  LiftEnergySolve.energyCore

public theorem LiftEnergyPhase.proof : LiftEnergyPhase.Stmt :=
  LiftEnergyPhase.phaseCore

public theorem LiftEnergyNormal.proof : LiftEnergyNormal.Stmt :=
  LiftEnergyNormal.normalCore

end BoundaryLayers
