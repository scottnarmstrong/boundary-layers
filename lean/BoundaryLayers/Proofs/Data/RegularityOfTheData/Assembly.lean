/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Data.RegularityOfTheData.Regularity
public import BoundaryLayers.Statements.Data.Regularity
import BoundaryLayers.Proofs.Data.WeakGradientAndFractionalNorms.Fractional
import BoundaryLayers.Proofs.Data.WeakGradientAndFractionalNorms.Main
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes
import BoundaryLayers.Proofs.Lift.PhysicalCalculus.Assembly

namespace BoundaryLayers

/-- The proof of `DataQuantitativeSobolev` is assembled from the background theorems in
`DataQuantitativeSobolev.of_inputs`. -/
public theorem DataQuantitativeSobolev.proof : DataQuantitativeSobolev.Stmt :=
  DataQuantitativeSobolev.of_inputs DataInputSizes.proof DataDirichletTwoPoint.proof
    DataNeumannTwoPoint.proof DataWeakFromSmooth.proof

/-- The proof of `DataQuantitativeHolder` is assembled from the background theorems in
`DataQuantitativeHolder.of_inputs`. -/
public theorem DataQuantitativeHolder.proof : DataQuantitativeHolder.Stmt :=
  DataQuantitativeHolder.of_inputs DataDirichletTwoPoint.proof DataNeumannTwoPoint.proof
    LiftDirichletTraceContinuous.proof

/-- The proof of `DataSZ16Sobolev` is assembled from the background theorems in
`DataSZ16Sobolev.of_inputs`. -/
public theorem DataSZ16Sobolev.proof : DataSZ16Sobolev.Stmt :=
  DataSZ16Sobolev.of_inputs DataInputSizes.proof DataDirichletTwoPoint.proof
    DataNeumannTwoPoint.proof DataWeakFromSmooth.proof DataFractionalFromSmooth.proof

end BoundaryLayers
