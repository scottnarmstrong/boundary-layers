/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Continuation.Main
public import BoundaryLayers.Proofs.Regularity.GraphFamily.Main
public import BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! The forward graph of a smooth family of dissipative evolutions. -/

public section

namespace BoundaryLayers

theorem RegGraphFamily.proof : RegGraphFamily.Stmt :=
  RegGraphFamily.of_inputs RegGraphSplit.proof RegGraphUnique.proof RegContinuation.proof

end BoundaryLayers
