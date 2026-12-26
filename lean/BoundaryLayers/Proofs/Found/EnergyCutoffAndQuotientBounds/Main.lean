/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.FlatRegularity
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.FlatEnergy
import BoundaryLayers.Proofs.Found.EnergyCutoffAndQuotientBounds.TangentialQuotients

namespace BoundaryLayers

/-- Local Caccioppoli with matched boundary data. SLN L459–474 and L6403–6422. -/
public theorem PatchCaccioppoli.proof : PatchCaccioppoli.Stmt :=
  PatchCaccioppoli.of_inputs DomainDivergence.proof

/-- Tangential H² estimate on flat patches. SZ16 L956–962. -/
public theorem FlatTangentialDerivative.proof : FlatTangentialDerivative.Stmt :=
  FlatTangentialDerivative.of_inputs CompactTestDensity.proof

end BoundaryLayers
