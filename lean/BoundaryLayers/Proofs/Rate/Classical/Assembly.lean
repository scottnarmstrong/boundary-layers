/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Rate.Classical.RateClassicalDirichlet
public import BoundaryLayers.Proofs.Rate.Classical.RateClassicalNeumann
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly

namespace BoundaryLayers

/-- The proof of `RateClassicalDirichlet` is assembled from the background theorems in
`RateClassicalDirichlet.of_inputs`. -/
public theorem RateClassicalDirichlet.proof : RateClassicalDirichlet.Stmt :=
  RateClassicalDirichlet.of_inputs BoundedSmoothSolve.proof

/-- The proof of `RateClassicalNeumann` is assembled from the background theorems in
`RateClassicalNeumann.of_inputs`. -/
public theorem RateClassicalNeumann.proof : RateClassicalNeumann.Stmt :=
  RateClassicalNeumann.of_inputs BoundedSmoothSolve.proof

end BoundaryLayers
