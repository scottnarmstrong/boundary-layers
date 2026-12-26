/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Exists
public import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Means
public import BoundaryLayers.Statements.Data.Formula
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Data.ProjectedNormalComparison.Assembly
import BoundaryLayers.Proofs.Lift.MainFamilies.Main

namespace BoundaryLayers

/-- The proof of `DataDirichletTwoPoint` is assembled from the background theorems in
`DataDirichletTwoPoint.of_inputs`. -/
public theorem DataDirichletTwoPoint.proof : DataDirichletTwoPoint.Stmt :=
  DataDirichletTwoPoint.of_inputs DataLayerTrace.proof CellHomogenizedEnergy.proof
    CellNormalInverse.proof

/-- The proof of `DataNeumannTwoPoint` is assembled from the background theorems in
`DataNeumannTwoPoint.of_inputs`. -/
public theorem DataNeumannTwoPoint.proof : DataNeumannTwoPoint.Stmt :=
  DataNeumannTwoPoint.of_inputs DataLayerTrace.proof CellHomogenizedEnergy.proof
    CellNormalInverse.proof

/-- The proof of `DataExists` is assembled from the background theorems in `DataExists.of_inputs`.
-/
public theorem DataExists.proof : DataExists.Stmt :=
  DataExists.of_inputs DataLayerTrace.proof CellHomogenizedEnergy.proof CellNormalInverse.proof
    LiftDirichletLayers.proof LiftNeumannLayers.proof

end BoundaryLayers
