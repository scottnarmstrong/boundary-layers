/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Main.Rates.Base
public import BoundaryLayers.Statements.Main.AKMP
public import BoundaryLayers.Statements.Main.Combined
public import BoundaryLayers.Statements.Main.SZ16
import BoundaryLayers.Proofs.Data.RegularityOfTheData.Assembly
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.Assembly
import BoundaryLayers.Proofs.Rate.Classical.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Rate.Classical.RateDatumFinite
import BoundaryLayers.Proofs.Rate.FirstOrderRate.Assembly
import BoundaryLayers.Proofs.Rate.FirstOrderRate.RateDirichletPower
import BoundaryLayers.Proofs.Rate.LimitDuality.Assembly
import BoundaryLayers.Proofs.Rate.LoadBounds.Assembly
import BoundaryLayers.Proofs.Rate.WeakNeumann.Main
import BoundaryLayers.Proofs.Rate.WeakNeumann.RateWeakNeumannUnique

namespace BoundaryLayers

/-- The proof of `Combined.DirichletRate` is assembled from the background theorems in
`Combined.DirichletRate.of_inputs`. -/
public theorem Combined.DirichletRate.proof : Combined.DirichletRate.Stmt :=
  Combined.DirichletRate.of_inputs DataExists.proof RateClassicalDirichlet.proof
    RateBoundedDirichlet.proof RateDatumFinite.proof RateDirichletL2.proof RateDirichletSup.proof
    RateDirichletPower.proof

/-- The proof of `Combined.NeumannRate` is assembled from the background theorems in
`Combined.NeumannRate.of_inputs`. -/
public theorem Combined.NeumannRate.proof : Combined.NeumannRate.Stmt :=
  Combined.NeumannRate.of_inputs DataExists.proof DataQuantitativeSobolev.proof
    RateCoefficientFinite.proof RateClassicalNeumann.proof RateWeakNeumannSolve.proof
    RateWeakNeumannUnique.proof RateCenteredLoads.proof RateDatumFinite.proof RateNeumannL2.proof

/-- The proof of `AKMP.Theorem11` is assembled from the background theorems in
`AKMP.Theorem11.of_inputs`. -/
public theorem AKMP.Theorem11.proof : AKMP.Theorem11.Stmt :=
  AKMP.Theorem11.of_inputs DataExists.proof RateClassicalDirichlet.proof
    RateBoundedDirichlet.proof RateDatumFinite.proof RateDirichletL2.proof RateDirichletSup.proof
    RateDirichletPower.proof DataSZ16Sobolev.proof DataQuantitativeSobolev.proof
    RateCoefficientFinite.proof

/-- The proof of `SZ16.Theorem12` is assembled from the background theorems in
`SZ16.Theorem12.of_inputs`. -/
public theorem SZ16.Theorem12.proof : SZ16.Theorem12.Stmt :=
  SZ16.Theorem12.of_inputs DataExists.proof DataSZ16Sobolev.proof RateClassicalDirichlet.proof
    RateBoundedDirichlet.proof RateDatumFinite.proof RateDirichletL2.proof

/-- The proof of `SZ16.Theorem11` is assembled from the background theorems in
`SZ16.Theorem11.of_inputs`. -/
public theorem SZ16.Theorem11.proof : SZ16.Theorem11.Stmt :=
  SZ16.Theorem11.of_inputs Combined.NeumannRate.proof DataSZ16Sobolev.proof

/-- The proof of `SZ16.Theorem11Compatible` is assembled from the background theorems in
`SZ16.Theorem11Compatible.of_inputs`. -/
public theorem SZ16.Theorem11Compatible.proof : SZ16.Theorem11Compatible.Stmt :=
  SZ16.Theorem11Compatible.of_inputs Combined.NeumannRate.proof

end BoundaryLayers
