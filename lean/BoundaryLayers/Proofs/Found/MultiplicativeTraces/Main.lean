/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Trace
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass

namespace BoundaryLayers

/-- The fixed-domain multiplicative trace estimate, as in KLS L2220–2223. -/
public theorem DomainTrace.proof : DomainTrace.Stmt :=
  DomainTrace.of_inputs DomainCollar.proof DomainSurfaceBall.proof

/-- The localized multiplicative trace estimate on the true face, as in KLS L2220–2223. -/
public theorem CapTrace.proof : CapTrace.Stmt :=
  CapTrace.of_inputs DomainCollar.proof DomainSurfaceBall.proof DomainClassBasic.proof

end BoundaryLayers
