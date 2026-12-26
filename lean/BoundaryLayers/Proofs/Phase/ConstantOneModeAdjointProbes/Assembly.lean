/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.ConstantOneModeAdjointProbes.ProbeSolve
public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.Assembly

namespace BoundaryLayers

/-- The proof of `PhaseProbeSolve` is assembled from the background theorems in
`PhaseProbeSolve.of_inputs`. -/
public theorem PhaseProbeSolve.proof : PhaseProbeSolve.Stmt :=
  PhaseProbeSolve.of_inputs PhaseEnergyCore.proof PhaseMovingCalculus.proof

end BoundaryLayers
