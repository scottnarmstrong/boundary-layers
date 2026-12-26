/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.WeightedConormalExtensionAndTrace.ConormalExtension
public import BoundaryLayers.Proofs.Data.WeightedConormalExtensionAndTrace.ForcedTrace
import BoundaryLayers.Proofs.Cell.Effective.Main

namespace BoundaryLayers

/-- The forced trace estimate in PROOF §7.5, with the coercive normal block
from AKMP L1030–1032. -/
public theorem DataForcedTrace.proof : DataForcedTrace.Stmt :=
  DataForcedTrace.of_inputs CellNormalInverse.proof

end BoundaryLayers
