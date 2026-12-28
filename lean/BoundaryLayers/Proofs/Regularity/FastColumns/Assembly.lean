/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.Main
public import BoundaryLayers.Proofs.Regularity.FastColumns.Columns

/-! The fast columns in signed polar coordinates. -/

namespace BoundaryLayers

public theorem RegFastColumns.proof : RegFastColumns.Stmt :=
  RegFastColumns.of_inputs RegFastContinuation.proof

end BoundaryLayers
