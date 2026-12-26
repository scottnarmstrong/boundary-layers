/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Coarea
public import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Cutoff
public import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.StripVolume
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main

namespace BoundaryLayers

/-- Inward collar coarea for the strip of SLN L2214–2220, with the surface measure
of AKMP L373. -/
public theorem DomainCollar.proof : DomainCollar.Stmt :=
  DomainCollar.of_inputs GraphSurfaceArea.proof DomainSurfaceBall.proof

end BoundaryLayers
