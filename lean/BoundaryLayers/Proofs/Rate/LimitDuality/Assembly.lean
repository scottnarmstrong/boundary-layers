/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.LimitDuality.RateBoundedDirichlet
public import BoundaryLayers.Proofs.Rate.LimitDuality.RateWeakLimitPairing
public import BoundaryLayers.Statements.Rate.Convergence
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lip.DirichletDual.Assembly
import BoundaryLayers.Proofs.Rate.Classical.Assembly
import BoundaryLayers.Proofs.Rate.WeakNeumann.RateSmoothHOneDense

namespace BoundaryLayers

/-- The proof of `RateBoundedDirichlet` is assembled from the background theorems in
`RateBoundedDirichlet.of_inputs`. -/
public theorem RateBoundedDirichlet.proof : RateBoundedDirichlet.Stmt :=
  RateBoundedDirichlet.of_inputs RateClassicalDirichlet.proof BoundedSmoothSolve.proof
    LipDirichletBoundary.proof

/-- The proof of `RateWeakLimitPairing` is assembled from the background theorems in
`RateWeakLimitPairing.of_inputs`. -/
public theorem RateWeakLimitPairing.proof : RateWeakLimitPairing.Stmt :=
  RateWeakLimitPairing.of_inputs RateSmoothHOneDense.proof

end BoundaryLayers
