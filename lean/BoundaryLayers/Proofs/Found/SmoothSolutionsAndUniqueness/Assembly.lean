/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Solvability
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.Main
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Main
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.Assembly

namespace BoundaryLayers

/-- The proof of `SmoothEnergySolution` is assembled from the background theorems in
`SmoothEnergySolution.of_inputs`. -/
public theorem SmoothEnergySolution.proof : SmoothEnergySolution.Stmt :=
  SmoothEnergySolution.of_inputs EnergyReconstruct.proof WeakPatchSmooth.proof

/-- The proof of `BoundedSmoothSolve` is assembled from the background theorems in
`BoundedSmoothSolve.of_inputs`. -/
public theorem BoundedSmoothSolve.proof : BoundedSmoothSolve.Stmt :=
  BoundedSmoothSolve.of_inputs EnergyReconstruct.proof WeakPatchSmooth.proof
    LocalizedVolumeLoad.proof ConvexMeanPoincare.proof DomainTrace.proof

end BoundaryLayers
