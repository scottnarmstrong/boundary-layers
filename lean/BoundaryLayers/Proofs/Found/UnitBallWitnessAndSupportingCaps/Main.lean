/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.ReferenceBallAndCaps
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass

/-! Reference geometry for AKMP L173–176 and the inward comparison at L1047–1068. -/

namespace BoundaryLayers

public theorem UnitBallDomain.proof : UnitBallDomain.Stmt :=
  UnitBallDomain.referenceBall

public theorem InwardHalfSpace.proof : InwardHalfSpace.Stmt :=
  InwardHalfSpace.of_inputs DomainClassBasic.proof

public theorem DomainCapVolume.proof : DomainCapVolume.Stmt :=
  DomainCapVolume.of_inputs DomainClassBasic.proof DomainClassCharts.proof

end BoundaryLayers
