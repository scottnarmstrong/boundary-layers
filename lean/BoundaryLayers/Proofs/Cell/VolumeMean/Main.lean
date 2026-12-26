/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.VolumeMean.WOneApproximation
import BoundaryLayers.Proofs.Cell.VolumeMean.VolumeMean
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main

namespace BoundaryLayers

/-- The quantitative volume pairing used in SZ16 L3769–3778. -/
public theorem CellOscillatingMean.proof : CellOscillatingMean.Stmt :=
  CellOscillatingMean.of_inputs DomainDivergence.proof

end BoundaryLayers
