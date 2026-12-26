/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Main.Data.Main
public import BoundaryLayers.Statements.Main.SZ17
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Data.RegularityOfTheData.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Rate.Classical.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Rate.LimitDuality.Assembly
import BoundaryLayers.Proofs.Rate.LoadBounds.Assembly
import BoundaryLayers.Proofs.Rate.WeakNeumann.Main
import BoundaryLayers.Proofs.Rate.WeakNeumann.RateWeakNeumannUnique

namespace BoundaryLayers

/-- The proof of `SZ17.Theorem11` is assembled from the background theorems in
`SZ17.Theorem11.of_inputs`. -/
public theorem SZ17.Theorem11.proof : SZ17.Theorem11.Stmt :=
  SZ17.Theorem11.of_inputs CellHasCells.proof DataExists.proof DataQuantitativeSobolev.proof
    RateCoefficientFinite.proof RateClassicalDirichlet.proof RateBoundedDirichlet.proof

/-- The proof of `SZ17.Theorem12` is assembled from the background theorems in
`SZ17.Theorem12.of_inputs`. -/
public theorem SZ17.Theorem12.proof : SZ17.Theorem12.Stmt :=
  SZ17.Theorem12.of_inputs CellHasCells.proof DataExists.proof DataQuantitativeSobolev.proof
    RateCoefficientFinite.proof RateClassicalNeumann.proof RateWeakNeumannSolve.proof
    RateWeakNeumannUnique.proof RateCenteredLoads.proof

end BoundaryLayers
