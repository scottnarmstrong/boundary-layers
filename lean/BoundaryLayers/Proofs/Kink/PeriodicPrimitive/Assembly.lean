/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.PeriodicPrimitive.Primitive
public import BoundaryLayers.Statements.Kink.Cells
import BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput

namespace BoundaryLayers

/-- The proof of `KinkPrimitive` is assembled from the background theorems in
`KinkPrimitive.of_inputs`. -/
public theorem KinkPrimitive.proof : KinkPrimitive.Stmt :=
  KinkPrimitive.of_inputs KinkCoefficient.proof

end BoundaryLayers
