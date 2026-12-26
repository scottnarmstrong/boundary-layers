/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.ProjectedEquationsOfTheTransform.RealAxis
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.KernelAction

namespace BoundaryLayers

/-- The proof of `PhaseRealAxis` is assembled from the background theorems in
`PhaseRealAxis.of_inputs`. -/
public theorem PhaseRealAxis.proof : PhaseRealAxis.Stmt :=
  PhaseRealAxis.of_inputs PhaseMovingCalculus.proof PhaseKernelAction.proof

end BoundaryLayers
