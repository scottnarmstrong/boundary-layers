/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.FixedRate.Smooth
public import BoundaryLayers.Proofs.Lip.FixedRate.Weak
public import BoundaryLayers.Statements.Lip.Rate
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.Assembly
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

namespace BoundaryLayers

/-- The proof of `LipFixedSmoothRate` is assembled from the background theorems in
`LipFixedSmoothRate.of_inputs`. -/
public theorem LipFixedSmoothRate.proof : LipFixedSmoothRate.Stmt :=
  LipFixedSmoothRate.of_inputs RateCoefficientFinite.proof SmoothEnergySolution.proof
    GlobalSmoothH2.proof

/-- The proof of `LipFixedL2Rate` is assembled from the background theorems in
`LipFixedL2Rate.of_inputs`. -/
public theorem LipFixedL2Rate.proof : LipFixedL2Rate.Stmt :=
  LipFixedL2Rate.of_inputs RateCoefficientFinite.proof SmoothEnergySolution.proof
    GlobalSmoothH2.proof

end BoundaryLayers
