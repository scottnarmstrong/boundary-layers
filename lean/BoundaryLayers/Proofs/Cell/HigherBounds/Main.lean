/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Potentials
import BoundaryLayers.Proofs.Cell.HigherBounds.HigherBounds
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Cell.HigherCells.HigherCells
import BoundaryLayers.Proofs.Cell.HigherCells.Main

/-! Uniform derivative bounds for the second correctors and potentials of SZ16 L3510–3579. -/

namespace BoundaryLayers

/-- The second correctors and both skew potentials admit bounds at every finite order. -/
public theorem CellHigherOrderBounds.proof : CellHigherOrderBounds.Stmt :=
  CellHigherOrderBounds.of_inputs TorusCellRepresentative.proof CellCorrectorBounds.proof
    CellFluxDefectBounds.proof CellFluxPotential.proof CellSecondCorrectors.proof
    CellThirdFlux.proof CellThirdPotential.proof CellSecondCorrectorBounds.proof

end BoundaryLayers
