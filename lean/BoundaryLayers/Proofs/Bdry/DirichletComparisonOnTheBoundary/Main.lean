/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.DirichletComparisonOnTheBoundary.BdryCompareDirichlet
public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Bdry.AffineCorrectorSolvabilityAndDirichletRemainder.Assembly
import BoundaryLayers.Proofs.Lip.DirichletDual.Assembly
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly

namespace BoundaryLayers

/-- Boundary comparison for the Dirichlet corrector, AKMP L1054–1071
and PROOF §6.3. The weighted trace and microscopic cap estimates are in
`BdryCompareDirichlet.of_inputs`. -/
public theorem BdryCompareDirichlet.proof : BdryCompareDirichlet.Stmt :=
  BdryCompareDirichlet.of_inputs BdryDirichletRemainder.proof LipDirichletBoundary.proof
    LocalSmoothEstimate.proof

end BoundaryLayers
