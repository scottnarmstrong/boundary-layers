/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.JetInduction
import BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.Main
import BoundaryLayers.Proofs.Found.WeakFlatCaccioppoli.Main

/-! Flat regularity, as in AKMP L962–968 and L997–1012 and SZ16 L983–1011.
The normal recovery and tangential equation are proved in the imported modules. -/

namespace BoundaryLayers

public theorem FlatHigherJet.proof : FlatHigherJet.Stmt :=
  FlatHigherJet.of_inputs FlatTangentialDerivative.proof FlatWeakCaccioppoli.proof

end BoundaryLayers
