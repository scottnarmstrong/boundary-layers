/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Main.Holder.Base
public import BoundaryLayers.Statements.Main.SZ17
import BoundaryLayers.Proofs.Data.RegularityOfTheData.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly

namespace BoundaryLayers

/-- The proof of `SZ17.HolderDirichlet` is assembled from the background theorems in
`SZ17.HolderDirichlet.of_inputs`. -/
public theorem SZ17.HolderDirichlet.proof : SZ17.HolderDirichlet.Stmt :=
  SZ17.HolderDirichlet.of_inputs DataExists.proof DataQuantitativeHolder.proof

/-- The proof of `SZ17.HolderNeumann` is assembled from the background theorems in
`SZ17.HolderNeumann.of_inputs`. -/
public theorem SZ17.HolderNeumann.proof : SZ17.HolderNeumann.Stmt :=
  SZ17.HolderNeumann.of_inputs DataExists.proof DataQuantitativeHolder.proof

end BoundaryLayers
