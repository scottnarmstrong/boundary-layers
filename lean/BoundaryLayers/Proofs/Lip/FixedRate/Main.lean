/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.FixedRate.TraceTest
import BoundaryLayers.Proofs.Rate.WeakNeumann.RateSmoothHOneDense

/-! The raw Neumann trace identity of SLN L581–591 with smooth energy density. -/

namespace BoundaryLayers

public theorem LipNeumannTraceTest.proof : LipNeumannTraceTest.Stmt :=
  LipNeumannTraceTest.of_inputs RateSmoothHOneDense.proof

end BoundaryLayers
