/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.CylinderFlux.CylinderFlux
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling

/-! The outward adjoint conormal datum of SZ16 L2222–2266. -/

namespace BoundaryLayers

public theorem CellNeumannLiftDatum.proof : CellNeumannLiftDatum.Stmt :=
  CellNeumannLiftDatum.of_inputs CellTangentialFlux.proof

end BoundaryLayers
