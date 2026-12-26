/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.ProjectedSolutionBoundsAndIncrements.AxisBound
public import BoundaryLayers.Proofs.Phase.ProjectedSolutionBoundsAndIncrements.AxisDifference
public import BoundaryLayers.Statements.Phase.Axis
import BoundaryLayers.Proofs.Phase.OneModeRealFourierIncrements.AxisIncrement
import BoundaryLayers.Proofs.Phase.OrthogonalProjectionAndCoercivity.AxisProjection
import BoundaryLayers.Proofs.Phase.OrthogonalProjectionAndCoercivity.ProjectedBound

namespace BoundaryLayers

/-- The proof of `PhaseAxisBound` is assembled from the background theorems in
`PhaseAxisBound.of_inputs`. -/
public theorem PhaseAxisBound.proof : PhaseAxisBound.Stmt :=
  PhaseAxisBound.of_inputs PhaseAxisProjection.proof PhaseProjectedBound.proof

/-- The proof of `PhaseAxisDifference` is assembled from the background theorems in
`PhaseAxisDifference.of_inputs`. -/
public theorem PhaseAxisDifference.proof : PhaseAxisDifference.Stmt :=
  PhaseAxisDifference.of_inputs PhaseAxisProjection.proof PhaseProjectedBound.proof
    PhaseAxisIncrement.proof

end BoundaryLayers
