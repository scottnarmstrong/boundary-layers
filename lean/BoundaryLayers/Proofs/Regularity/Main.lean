/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Assembly
public import BoundaryLayers.Proofs.Regularity.PoleAssembly.Main
public import BoundaryLayers.Proofs.Regularity.SlowColumns.Main
public import BoundaryLayers.Proofs.Regularity.FastColumns.Assembly
public import BoundaryLayers.Proofs.Regularity.SlowBlock.Main
public import BoundaryLayers.Proofs.Regularity.BallSlope.Dirichlet
public import BoundaryLayers.Proofs.Regularity.BallSlope.Neumann
public import BoundaryLayers.Proofs.Regularity.Symbol.Main

/-! The outputs with finitely many modes near a rational direction, without further hypotheses. -/

public section

namespace BoundaryLayers

theorem RegPoleValue.proof : RegPoleValue.Stmt :=
  RegPoleValue.of_inputs RegSlowColumns.proof RegFastColumns.proof

theorem RegBallPole.proof : RegBallPole.Stmt :=
  RegBallPole.of_inputs RegPoleValue.proof

theorem RegSlowBlock.proof : RegSlowBlock.Stmt :=
  RegSlowBlock.of_inputs RegSlowColumns.proof RegFastColumns.proof RegSymbol.proof

theorem RegBallSlopeDirichlet.proof : RegBallSlopeDirichlet.Stmt :=
  RegBallSlopeDirichlet.of_inputs RegSlowBlock.proof RegSymbol.proof

theorem RegBallSlopeNeumann.proof : RegBallSlopeNeumann.Stmt :=
  RegBallSlopeNeumann.of_inputs RegSlowBlock.proof RegSymbol.proof

end BoundaryLayers
