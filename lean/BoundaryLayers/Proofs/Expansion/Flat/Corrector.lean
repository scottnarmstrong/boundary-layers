/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
import BoundaryLayers.Proofs.Cell.CellColumns.Main

/-! Existence and uniqueness of the cell correctors. -/

namespace BoundaryLayers

public theorem Expansion.CorrectorExists.proof : Expansion.CorrectorExists.Stmt :=
  fun {d m} ell A hA hs => CellCorrectors.proof d m ell A hA hs

end BoundaryLayers
