/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.SurfaceGraphArea.SurfaceArea
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass

namespace BoundaryLayers

/-- Uniform surface growth for the smooth domains of AKMP L173–176 and the half-spaces
of SZ16 L773–778. -/
public theorem DomainSurfaceBall.proof : DomainSurfaceBall.Stmt :=
  DomainSurfaceBall.of_inputs DomainClassCharts.proof

end BoundaryLayers
