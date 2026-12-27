/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Admissible.Exists
public import BoundaryLayers.Proofs.Expansion.Admissible.Extend
public import BoundaryLayers.Proofs.Expansion.Bulk.Sup
public import BoundaryLayers.Proofs.Expansion.Collar.Main
public import BoundaryLayers.Proofs.Expansion.Decay.Half
public import BoundaryLayers.Proofs.Expansion.DomainElliptic.Local
public import BoundaryLayers.Proofs.Expansion.DomainElliptic.Solve
public import BoundaryLayers.Proofs.Expansion.Flat.Corrector
public import BoundaryLayers.Proofs.Expansion.Flat.NoLimit
public import BoundaryLayers.Proofs.Expansion.Flat.NoRate
public import BoundaryLayers.Proofs.Expansion.Induction.Layers
public import BoundaryLayers.Proofs.Expansion.Induction.Recursion
public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Unique
public import BoundaryLayers.Proofs.Expansion.LayerFirst.Column
public import BoundaryLayers.Proofs.Expansion.LayerFirst.Main
public import BoundaryLayers.Proofs.Expansion.LayerNext.Main
public import BoundaryLayers.Proofs.Expansion.Lower.Main
public import BoundaryLayers.Proofs.Expansion.Lower.Relative
public import BoundaryLayers.Proofs.Expansion.Main.AllOrders
public import BoundaryLayers.Proofs.Expansion.Main.Bounds
public import BoundaryLayers.Proofs.Expansion.Main.LrBounds
public import BoundaryLayers.Proofs.Expansion.Main.Solution
public import BoundaryLayers.Proofs.Expansion.Residual.Main
public import BoundaryLayers.Proofs.Expansion.Residual.TermBounds
public import BoundaryLayers.Proofs.Expansion.Solvable.Main
public import BoundaryLayers.Proofs.Expansion.StageInterior.Main
public import BoundaryLayers.Proofs.Expansion.Stages.Cells
public import BoundaryLayers.Proofs.Expansion.Stages.Flux
public import BoundaryLayers.Proofs.Expansion.Stages.Trace
public import BoundaryLayers.Proofs.Expansion.Support.DomainEnergy
public import BoundaryLayers.Proofs.Expansion.Support.Extension

/-! The theorems of the expansion paper without open inputs, put together from the lemmas. -/

namespace BoundaryLayers

/-! ### The domain -/

/-- The solution for a load near one point. Expansion paper, Lemma 5.1. -/
public theorem Expansion.AdjointBound.proof : Expansion.AdjointBound.Stmt :=
  Expansion.AdjointBound.of_inputs Expansion.DomainLocal.proof Expansion.DomainSolve.proof

/-- The supremum of the solution for a source near the boundary. Expansion paper, Proposition 5.2. -/
public theorem Expansion.BulkSup.proof : Expansion.BulkSup.Stmt :=
  Expansion.BulkSup.of_inputs Expansion.DomainLocal.proof Expansion.DomainSolve.proof

/-! ### The layers -/

/-- The first layer on a piece. Expansion paper, Lemma 6.2. -/
public theorem Expansion.LayerFirst.proof : Expansion.LayerFirst.Stmt :=
  Expansion.LayerFirst.of_inputs Expansion.HalfDecay.proof

/-- All layers of one piece. Expansion paper, Proposition 6.1. -/
public theorem Expansion.LayerColumn.proof : Expansion.LayerColumn.Stmt :=
  Expansion.LayerColumn.of_inputs Expansion.LayerFirst.proof Expansion.LayerNext.proof

/-! ### The induction over the orders -/

/-- The layers of the order `j`. Expansion paper, proof of Proposition 7.1. -/
public theorem Expansion.StageLayers.proof : Expansion.StageLayers.Stmt :=
  Expansion.StageLayers.of_inputs Expansion.LayerColumn.proof Expansion.LayerUnique.proof

/-- The interior functions of the order `j`. Expansion paper, proof of Proposition 7.1. -/
public theorem Expansion.StageInterior.proof : Expansion.StageInterior.Stmt :=
  Expansion.StageInterior.of_inputs Expansion.StageTrace.proof Expansion.StageCells.proof
    Expansion.BulkSup.proof Expansion.DomainLocal.proof

/-- All estimates of the recursion. Expansion paper, Proposition 7.1. -/
public theorem Expansion.RecursionBounds.proof : Expansion.RecursionBounds.Stmt :=
  Expansion.RecursionBounds.of_inputs Expansion.StageLayers.proof Expansion.StageInterior.proof
    Expansion.FluxFacts.proof

/-- The terms of the expansion. Expansion paper, Lemma 8.1. -/
public theorem Expansion.TermBounds.proof : Expansion.TermBounds.Stmt :=
  Expansion.TermBounds.of_inputs Expansion.RecursionBounds.proof

/-- The equation for the expansion. Expansion paper, Lemma 8.2. -/
public theorem Expansion.Residual.proof : Expansion.Residual.Stmt :=
  Expansion.Residual.of_inputs Expansion.RecursionBounds.proof

/-! ### The main theorems -/

/-- Existence and uniqueness of the solution of the oscillating problem. -/
public theorem Expansion.SolutionExists.proof : Expansion.SolutionExists.Stmt :=
  Expansion.SolutionExists.of_inputs Expansion.DomainSolve.proof

/-- Every admissible family can be extended to higher orders. Expansion paper, Proposition 2.2. -/
public theorem Expansion.AdmissibleExtend.proof : Expansion.AdmissibleExtend.Stmt :=
  Expansion.AdmissibleExtend.of_inputs Expansion.Extension.proof

/-- The recursion has exactly one solution. -/
public theorem Expansion.Solvable.proof : Expansion.Solvable.Stmt :=
  Expansion.Solvable.of_inputs Expansion.LayerFirst.proof Expansion.LayerNext.proof
    Expansion.LayerUnique.proof Expansion.FluxFacts.proof Expansion.DomainSolve.proof

/-- **The expansion to all orders**, in the supremum norm, with all derivatives, up to the boundary. -/
public theorem Expansion.Bounds.proof : Expansion.Bounds.Stmt :=
  Expansion.Bounds.of_inputs Expansion.Solvable.proof Expansion.TermBounds.proof
    Expansion.Residual.proof Expansion.DomainLocal.proof Expansion.DomainEnergy.proof

/-- **The expansion to all orders**, for given coefficients and data. Expansion paper, Theorem 1.1. -/
public theorem Expansion.AllOrders.proof : Expansion.AllOrders.Stmt :=
  Expansion.AllOrders.of_inputs Expansion.CollarExists.proof Expansion.CorrectorExists.proof
    Expansion.SolutionExists.proof Expansion.AdmissibleExists.proof Expansion.Solvable.proof
    Expansion.Bounds.proof

/-- The error in `L^r`, with a constant which does not depend on `r`. -/
public theorem Expansion.LrBounds.proof : Expansion.LrBounds.Stmt :=
  Expansion.LrBounds.of_inputs Expansion.Bounds.proof

/-- The gradient of the solution from below. -/
public theorem Expansion.GradientLower.proof : Expansion.GradientLower.Stmt :=
  Expansion.GradientLower.of_inputs Expansion.Bounds.proof Expansion.Solvable.proof

/-- The error relative to the gradient of the solution. -/
public theorem Expansion.RelativeError.proof : Expansion.RelativeError.Stmt :=
  Expansion.RelativeError.of_inputs Expansion.LrBounds.proof

/-- No rate at a flat piece with a suitable irrational normal. Expansion paper, Proposition 1.4. -/
public theorem Expansion.FlatNoRate.proof : Expansion.FlatNoRate.Stmt :=
  Expansion.FlatNoRate.of_inputs Expansion.DomainSolve.proof

end BoundaryLayers
