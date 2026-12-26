/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Main.Higher.Base
public import BoundaryLayers.Statements.Main.SZ16
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Cell.HigherBounds.Main
import BoundaryLayers.Proofs.Cell.HigherCells.HigherCells
import BoundaryLayers.Proofs.Rate.Classical.Assembly
import BoundaryLayers.Proofs.Rate.HigherRate.Assembly
import BoundaryLayers.Proofs.Rate.WeakNeumann.RateWeakNeumannUnique

namespace BoundaryLayers

/-- The proof of `SZ16.Theorem91` is assembled from the background theorems in
`SZ16.Theorem91.of_inputs`. -/
public theorem SZ16.Theorem91.proof : SZ16.Theorem91.Stmt :=
  SZ16.Theorem91.of_inputs CellHasCells.proof CellHigherOrderBounds.proof CellThirdFlux.proof
    RateClassicalNeumann.proof RateWeakNeumannUnique.proof RateHigherExpansion.proof

end BoundaryLayers
