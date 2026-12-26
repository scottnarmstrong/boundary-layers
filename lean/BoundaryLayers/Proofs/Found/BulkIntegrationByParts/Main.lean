/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.BulkGreen
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Divergence
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.SurfaceArea

namespace BoundaryLayers

/-- The bulk divergence formula with outward normal flux. SLN L13641–13665. -/
public theorem DomainDivergence.proof : DomainDivergence.Stmt :=
  DomainDivergence.of_inputs GraphSurfaceArea.proof DomainSurfaceBall.proof

/-- Green's first identity with outward conormal flux. SLN L15954–15961. -/
public theorem DomainGreen.proof : DomainGreen.Stmt :=
  DomainGreen.of_inputs GraphSurfaceArea.proof DomainSurfaceBall.proof

end BoundaryLayers
