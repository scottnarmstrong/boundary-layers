/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Loads
import BoundaryLayers.Proofs.Found.LocalizedScalarAndFluxLoads.Loads
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass

/-! Localized volume loads and cap fluxes. SLN L580–593 and L615–637. -/

namespace BoundaryLayers

public theorem LocalizedVolumeLoad.proof : LocalizedVolumeLoad.Stmt :=
  LocalizedVolumeLoad.of_inputs ConvexMeanPoincare.proof CapZeroPoincare.proof
    DomainClassBasic.proof

public theorem CapFluxRepresentation.proof : CapFluxRepresentation.Stmt :=
  CapFluxRepresentation.of_inputs ConvexMeanPoincare.proof DomainClassBasic.proof

end BoundaryLayers
