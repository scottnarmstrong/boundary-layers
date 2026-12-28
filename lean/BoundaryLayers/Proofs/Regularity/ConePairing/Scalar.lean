/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
import all BoundaryLayers.Proofs.Regularity.Symbol.Scalar

/-! The symbol for a scalar equation with symmetric coefficients. -/

namespace BoundaryLayers

public theorem symbolScalar_formula : SymbolScalar.Stmt := by
  intro d ell H n ξ he hs hn hξ ho
  simpa only [scalarForm] using symbol_tensorMap_scalar he hs n ξ hn hξ ho

end BoundaryLayers
