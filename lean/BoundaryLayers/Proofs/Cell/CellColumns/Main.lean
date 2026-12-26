/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.GalerkinLimit.Main
import BoundaryLayers.Proofs.Cell.PeriodicEstimates.Main

/-! Normalized first cell correctors and their uniform derivative bounds.
See SZ16 L486–499, SLN L746–774, and PROOF §7. -/

namespace BoundaryLayers

/-- Solve the affine cell equation with positive divergence forcing and zero volume source. -/
public theorem CellCorrectors.proof : CellCorrectors.Stmt :=
  CellCorrectors.of_inputs TorusPeriodicSolve.proof TorusPeriodicUnique.proof

/-- Apply the periodic bounds to the affine coefficient column. -/
public theorem CellCorrectorBounds.proof : CellCorrectorBounds.Stmt :=
  CellCorrectorBounds.of_inputs TorusCellRepresentative.proof TorusPeriodicBounds.proof

end BoundaryLayers
