/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.LaplaceModes.Modes
public import BoundaryLayers.Statements.Kink.Profiles
import BoundaryLayers.Proofs.Kink.ExponentialProfile.Assembly
import BoundaryLayers.Proofs.Kink.ProjectedGeometryAndNormalBlock.RhoNormalBlock

namespace BoundaryLayers

/-- The proof of `KinkHarmonicModes` is assembled from the background theorems in
`KinkHarmonicModes.of_inputs`. -/
public theorem KinkHarmonicModes.proof : KinkHarmonicModes.Stmt :=
  KinkHarmonicModes.of_inputs KinkExtension.proof KinkRho.proof

end BoundaryLayers
