/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.LaminateCellColumns.Cells
public import BoundaryLayers.Statements.Kink.Cells
import BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig

namespace BoundaryLayers

/-- The proof of `KinkCells` is assembled from the background theorems in `KinkCells.of_inputs`. -/
public theorem KinkCells.proof : KinkCells.Stmt :=
  KinkCells.of_inputs KinkCoefficient.proof KinkCoordinateAverage.proof KinkTrigAverage.proof

end BoundaryLayers
