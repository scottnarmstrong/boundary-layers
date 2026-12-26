/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Potentials
import BoundaryLayers.Proofs.Cell.FirstFlux.FirstFlux
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.Poisson.Main

/-! First-order flux defects and skew potentials.
See SZ16 L736–753 and L3510–3524, and SLN L1956–2002. -/

namespace BoundaryLayers

/-- The first-order flux defect is smooth, normalized, and divergence free. -/
public theorem CellFluxDefect.proof : CellFluxDefect.Stmt :=
  CellFluxDefect.of_inputs CellAffineReduction.proof

/-- The corrected flux and its cell mean give uniform bounds on the defect. -/
public theorem CellFluxDefectBounds.proof : CellFluxDefectBounds.Stmt :=
  CellFluxDefectBounds.of_inputs CellAffineReduction.proof CellCorrectorBounds.proof

/-- The normalized defect admits a skew potential with uniform derivative bounds. -/
public theorem CellFluxPotential.proof : CellFluxPotential.Stmt :=
  CellFluxPotential.of_inputs CellAffineReduction.proof TorusSkewPotential.proof

end BoundaryLayers
