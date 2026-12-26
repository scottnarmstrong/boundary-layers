/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

namespace BoundaryLayers

/-- Coordinate derivatives have zero mean on the periodic cell
(SZ16 L162–164 and SZ17 L164–174). -/
public theorem TorusAverageDeriv.proof : TorusAverageDeriv.Stmt :=
  TorusAverageDeriv.of_inputs TorusSmoothData.proof

/-- Integration by parts for the periodic cell pairing (SZ17 L497–503). -/
public theorem TorusInnerIBP.proof : TorusInnerIBP.Stmt :=
  TorusInnerIBP.of_inputs TorusSmoothData.proof

end BoundaryLayers
