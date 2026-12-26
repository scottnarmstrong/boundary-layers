/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.SkewTwoScalePairingIdentity.ProbeIdentity
public import BoundaryLayers.Statements.Phase.SmallMode
import BoundaryLayers.Proofs.Phase.TwoScaleProbeFluxIdentity.ProbeFlux

namespace BoundaryLayers

/-- The proof of `PhaseProbeIdentity` is assembled from the background theorems in
`PhaseProbeIdentity.of_inputs`. -/
public theorem PhaseProbeIdentity.proof : PhaseProbeIdentity.Stmt :=
  PhaseProbeIdentity.of_inputs PhaseProbeFlux.proof

end BoundaryLayers
