/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.CapRate.Rate
public import BoundaryLayers.Statements.Lip.Rate
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Found.LocalAndGlobalH2.Assembly
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Found.StripBoundsAndReflection.StripExtension
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
import BoundaryLayers.Proofs.Lip.Cutoff.Main

namespace BoundaryLayers

/-- The proof of `LipLocalizedRate` is assembled from the background theorems in
`LipLocalizedRate.of_inputs`. -/
public theorem LipLocalizedRate.proof : LipLocalizedRate.Stmt :=
  LipLocalizedRate.of_inputs LipCoefficientRescale.proof LipCutoffRate.proof
    SmoothEnergySolution.proof GlobalSmoothH2.proof CellHomogenizedEnergy.proof
    DomainStripL2.proof

end BoundaryLayers
