/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.BdryKernelBounds
public import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.BdryKernelDivergence
public import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.BdrySkewIdentity
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main

namespace BoundaryLayers

/-- Weak divergence of the skew potential, PROOF §5.2. -/
public theorem BdrySkewIdentity.proof : BdrySkewIdentity.Stmt :=
  BdrySkewIdentity.of_inputs DomainDivergence.proof

end BoundaryLayers
