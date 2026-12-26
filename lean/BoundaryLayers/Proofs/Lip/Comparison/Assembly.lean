/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.Comparison.Step
public import BoundaryLayers.Statements.Lip.Comparison
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lip.CapRate.Assembly

namespace BoundaryLayers

/-- The proof of `LipOneStep` is assembled from the background theorems in `LipOneStep.of_inputs`.
-/
public theorem LipOneStep.proof : LipOneStep.Stmt :=
  LipOneStep.of_inputs LipLocalizedRate.proof SmoothEnergySolution.proof

end BoundaryLayers
