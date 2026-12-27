/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Decay.Forced
import BoundaryLayers.Proofs.Expansion.WeightedEnergy.Main

/-! The decay of the forced layers without hypotheses. Expansion paper, Lemma 6.3. -/

namespace BoundaryLayers

/-- Expansion paper, Lemma 6.3. -/
public theorem Expansion.ForcedDecay.proof : Expansion.ForcedDecay.Stmt :=
  Expansion.ForcedDecay.of_inputs Expansion.WeightedEnergy.proof

end BoundaryLayers
