/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.MicroscopicCapAndNeumannRemainder.BdryNeumannRemainder
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Lip.NeumannBoundary.Assembly
import BoundaryLayers.Proofs.Lip.DirichletDual.Assembly

namespace BoundaryLayers

/-- Microscopic conormal interpolation, SLN L9576–9597 and PROOF §4.2. -/
public theorem BdryConormalCap.proof : BdryConormalCap.Stmt :=
  BdryConormalCap.of_inputs LocalSmoothEstimate.proof

/-- Neumann corrector remainder estimates, KLS L773–805 and SZ16 L701–757,
with the conormal sign at SZ16 L2229–2231. -/
public theorem BdryNeumannRemainder.proof : BdryNeumannRemainder.Stmt :=
  BdryNeumannRemainder.of_inputs LocalSmoothEstimate.proof
    LipNeumannBoundary.proof LipDirichletBoundary.proof

end BoundaryLayers
