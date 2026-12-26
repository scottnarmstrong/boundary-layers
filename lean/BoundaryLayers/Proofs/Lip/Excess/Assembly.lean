/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.Excess.Step
public import BoundaryLayers.Statements.Lip.Iteration
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Lip.Comparison.Assembly

namespace BoundaryLayers

/-- The proof of `LipExcessStep` is assembled from the background theorems in
`LipExcessStep.of_inputs`. -/
public theorem LipExcessStep.proof : LipExcessStep.Stmt :=
  LipExcessStep.of_inputs LipOneStep.proof LocalSmoothEstimate.proof

/-- The proof of `LipCenteredOscillation` is assembled from the background theorems in
`LipCenteredOscillation.of_inputs`. -/
public theorem LipCenteredOscillation.proof : LipCenteredOscillation.Stmt :=
  LipCenteredOscillation.of_inputs LipOneStep.proof LocalSmoothEstimate.proof

end BoundaryLayers
