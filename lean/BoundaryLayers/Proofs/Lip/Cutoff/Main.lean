/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
public import BoundaryLayers.Statements.Lip.Rate
import BoundaryLayers.Proofs.Lip.Cutoff.Rate
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Cutoff
import BoundaryLayers.Proofs.Found.StripBoundsAndReflection.StripExtension
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.FirstFlux.Main

namespace BoundaryLayers

/-- The common-load cutoff estimate with the collar estimate of SLN L2872–2888
and the skew flux convention of SZ16 L3510–3524. -/
public theorem LipCutoffRate.proof : LipCutoffRate.Stmt :=
  LipCutoffRate.of_inputs CollarCutoff.proof DomainStripL2.proof
    SmoothEnergyMembership.proof CellCorrectorBounds.proof CellFluxDefectBounds.proof
    CellFluxPotential.proof

end BoundaryLayers
