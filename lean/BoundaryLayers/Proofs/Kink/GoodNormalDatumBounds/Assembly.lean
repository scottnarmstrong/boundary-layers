/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Kink.GoodNormalDatumBounds.DataBounds
public import BoundaryLayers.Statements.Kink.DataBounds
import BoundaryLayers.Proofs.Kink.DirichletComparison.Assembly
import BoundaryLayers.Proofs.Kink.DirichletReduction.Assembly
import BoundaryLayers.Proofs.Kink.NeumannComparison.Assembly
import BoundaryLayers.Proofs.Kink.NeumannReduction.Main
import BoundaryLayers.Proofs.Kink.ProjectedGeometryAndNormalBlock.RhoNormalBlock

namespace BoundaryLayers

/-- The proof of `KinkDirichletDataBounds` is assembled from the background theorems in
`KinkDirichletDataBounds.of_inputs`. -/
public theorem KinkDirichletDataBounds.proof : KinkDirichletDataBounds.Stmt :=
  KinkDirichletDataBounds.of_inputs KinkDirichletReduction.proof KinkDirichletLayer.proof
    KinkRho.proof KinkNormalBlock.proof

/-- The proof of `KinkNeumannDataBounds` is assembled from the background theorems in
`KinkNeumannDataBounds.of_inputs`. -/
public theorem KinkNeumannDataBounds.proof : KinkNeumannDataBounds.Stmt :=
  KinkNeumannDataBounds.of_inputs KinkNeumannReduction.proof KinkNeumannLayer.proof KinkRho.proof
    KinkNormalBlock.proof

end BoundaryLayers
