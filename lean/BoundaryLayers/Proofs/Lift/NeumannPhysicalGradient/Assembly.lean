/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.NeumannPhysicalGradient.Main
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Found.SmoothSolutionsAndUniqueness.Assembly
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
import BoundaryLayers.Proofs.Lip.DipoleGradient.Assembly
import BoundaryLayers.Proofs.Lip.DipoleValue.Values

namespace BoundaryLayers

/-- The proof of `LiftNeumannGradient` is assembled from the background theorems in
`LiftNeumannGradient.of_inputs`. -/
public theorem LiftNeumannGradient.proof : LiftNeumannGradient.Stmt :=
  LiftNeumannGradient.of_inputs LiftLeafCalculus.proof LiftGradSlab.proof
    LiftHomogeneousEnergy.proof LipDipoleGradient.proof LipDecayToConstant.proof
    SmoothEnergySolution.proof

end BoundaryLayers
