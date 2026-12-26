/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.UniformPotentialBoundWithTheTrueSurfaceTerm.BdryPotentialBound
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.StripVolume

namespace BoundaryLayers

/-- The depth potential estimate in PROOF §5.2, with the depth weight of KLS L786–791. -/
public theorem BdryDepthPotential.proof : BdryDepthPotential.Stmt :=
  BdryDepthPotential.of_inputs FixedCollarVolume.proof LocalCollarVolume.proof

end BoundaryLayers
