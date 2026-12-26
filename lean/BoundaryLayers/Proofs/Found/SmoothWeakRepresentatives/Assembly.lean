/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.SmoothWeakRepresentatives.WeakRegularity
public import BoundaryLayers.Statements.Found.WeakRegularity
import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.Main

namespace BoundaryLayers

/-- The proof of `WeakPatchSmooth` is assembled from the background theorems in
`WeakPatchSmooth.of_inputs`. -/
public theorem WeakPatchSmooth.proof : WeakPatchSmooth.Stmt :=
  WeakPatchSmooth.of_inputs FlatHigherJet.proof

end BoundaryLayers
