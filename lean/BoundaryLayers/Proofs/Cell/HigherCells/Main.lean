/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.HigherCells.HigherCells
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Cell.GalerkinLimit.Main
import BoundaryLayers.Proofs.Cell.PeriodicEstimates.Main
import BoundaryLayers.Proofs.Cell.Poisson.Main

/-! The normalized higher cell problems and flux identities of SZ16 L3525–3579. -/

namespace BoundaryLayers

/-- The normalized second cell columns exist uniquely, as in SZ16 L3525–3535. -/
public theorem CellSecondCorrectors.proof : CellSecondCorrectors.Stmt :=
  CellSecondCorrectors.of_inputs CellFluxDefect.proof TorusPeriodicSolve.proof
    TorusPeriodicUnique.proof

/-- The centered third-order flux has a skew potential, as in SZ16 L3574–3579. -/
public theorem CellThirdPotential.proof : CellThirdPotential.Stmt :=
  CellThirdPotential.of_inputs TorusSkewPotential.proof

/-- Uniform derivative bounds for the second cell columns of SZ16 L3525–3535. -/
public theorem CellSecondCorrectorBounds.proof : CellSecondCorrectorBounds.Stmt :=
  CellSecondCorrectorBounds.of_inputs CellFluxDefect.proof CellFluxDefectBounds.proof
    CellCorrectorBounds.proof TorusPeriodicBounds.proof

end BoundaryLayers
