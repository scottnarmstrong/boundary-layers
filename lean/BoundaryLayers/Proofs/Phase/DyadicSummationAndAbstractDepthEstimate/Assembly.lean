/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.DyadicSummationAndAbstractDepthEstimate.AxisL1
public import BoundaryLayers.Statements.Phase.Axis
import BoundaryLayers.Proofs.Phase.ClassicalFourierPlancherelAndAnnulus.DepthAnnulus
import BoundaryLayers.Proofs.Phase.ClassicalFourierPlancherelAndAnnulus.FourierL1L2
import BoundaryLayers.Proofs.Phase.ProjectedSolutionBoundsAndIncrements.Assembly

namespace BoundaryLayers

/-- The proof of `PhaseAxisL1` is assembled from the background theorems in `PhaseAxisL1.of_inputs`.
-/
public theorem PhaseAxisL1.proof : PhaseAxisL1.Stmt :=
  PhaseAxisL1.of_inputs PhaseFourierL1L2.proof PhaseAxisDifference.proof PhaseDepthAnnulus.proof

end BoundaryLayers
