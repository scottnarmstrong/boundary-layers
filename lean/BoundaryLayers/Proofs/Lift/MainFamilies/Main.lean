/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Lift.MainFamilies.MainFamilies
import BoundaryLayers.Proofs.Lift.TailEnergy.Assembly
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.VariationalTests.Assembly

namespace BoundaryLayers

/-- Boundedness and full phase energy from the homogeneous tail.
AKMP L819–838, SZ16 L1020–1049 and SZ17 L1230–1253. -/
public theorem LiftNeumannClass.proof : LiftNeumannClass.Stmt :=
  LiftNeumannClass.of_inputs LiftTailEnergy.proof LiftSlabInterpolation.proof

/-- The adjoint Dirichlet columns. AKMP L819–829 and L1598–1607,
SZ17 L642–659. -/
public theorem LiftDirichletLayers.proof : LiftDirichletLayers.Stmt :=
  LiftDirichletLayers.of_inputs LiftForcedSolve.proof LiftForcedUnique.proof

/-- The normalized adjoint Neumann columns. SZ16 L1039–1061 and L2222–2269. -/
public theorem LiftNeumannLayers.proof : LiftNeumannLayers.Stmt :=
  LiftNeumannLayers.of_inputs LiftTailEnergy.proof LiftSlabInterpolation.proof
    LiftConormalSolve.proof LiftForcedUnique.proof

end BoundaryLayers
