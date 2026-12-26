/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Correctors

import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.Effective.HasCells
import BoundaryLayers.Proofs.Cell.FirstFlux.Main

/-! The adjoint and homogenized cell tensors of SZ17 L491–509.
The adjoint identity is in SLN L1041–1078. The normal block is used in AKMP L1030–1032. -/

namespace BoundaryLayers

public theorem CellAdjointEffective.proof : CellAdjointEffective.Stmt :=
  CellAdjointEffective.of_inputs CellAdjointCoefficients.proof CellFluxDefect.proof

public theorem CellHomogenizedEnergy.proof : CellHomogenizedEnergy.Stmt :=
  CellHomogenizedEnergy.of_inputs CellFluxDefect.proof

public theorem CellNormalInverse.proof : CellNormalInverse.Stmt :=
  EffectiveCell.normal_inverse

public theorem CellHasCells.proof : CellHasCells.Stmt :=
  CellHasCells.of_inputs CellAdjointCoefficients.proof CellCorrectors.proof CellFluxDefect.proof

end BoundaryLayers
