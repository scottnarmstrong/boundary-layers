/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.Microscopic.Adjoint
public import BoundaryLayers.Proofs.Lip.Microscopic.Trace
public import BoundaryLayers.Statements.Lip.Boundary
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.Assembly
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lip.DipoleGradient.Assembly
import BoundaryLayers.Proofs.Lip.DipoleValue.Values
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

namespace BoundaryLayers

/-- The proof of `LipMicroscopicTraces` is assembled from the background theorems in
`LipMicroscopicTraces.of_inputs`. -/
public theorem LipMicroscopicTraces.proof : LipMicroscopicTraces.Stmt :=
  LipMicroscopicTraces.of_inputs LocalSmoothH2.proof RateCoefficientFinite.proof

/-- The proof of `LipMicroscopicAdjoint` is assembled from the background theorems in
`LipMicroscopicAdjoint.of_inputs`. -/
public theorem LipMicroscopicAdjoint.proof : LipMicroscopicAdjoint.Stmt :=
  LipMicroscopicAdjoint.of_inputs RateCoefficientFinite.proof LipDipoleGradient.proof
    LipOffRepresentative.proof LipDecayToConstant.proof SmoothEnergySolution.proof
    LocalSmoothH2.proof GlobalSmoothH2.proof LocalSmoothEstimate.proof

end BoundaryLayers
