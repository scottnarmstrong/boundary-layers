/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.TailDecay.TailDecay
public import BoundaryLayers.Proofs.Lift.TailDecay.TailFormula
import BoundaryLayers.Proofs.Lift.TailEnergy.Assembly
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.PhysicalCalculus
import BoundaryLayers.Proofs.Bdry.ExactGraphIdentityAndPlanarFactors.Assembly

namespace BoundaryLayers

/-- SZ17 L1329–1403 and AKMP L807–838. -/
public theorem LiftDecay.proof : LiftDecay.Stmt :=
  LiftDecay.of_inputs LiftTailEnergy.proof LiftSlabInterpolation.proof

/-- SZ17 L642–672 and AKMP L1598–1607. -/
public theorem LiftDirichletTailFormula.proof : LiftDirichletTailFormula.Stmt :=
  LiftDirichletTailFormula.of_inputs LiftGradSlab.proof LiftLeafCalculus.proof
    BdryFlatDirichletFactor.proof

end BoundaryLayers
