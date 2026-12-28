/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.Dirichlet
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.Main
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Main
public import BoundaryLayers.Proofs.Regularity.PhaseExpansion.Kernels
public import BoundaryLayers.Proofs.Regularity.LayerExpansion.Main
public import BoundaryLayers.Proofs.Regularity.LaminateCells.DirichletFinish
public import BoundaryLayers.Proofs.Regularity.LaminateCells.NeumannFinish
public import BoundaryLayers.Proofs.Regularity.LaminateWeak.Main
public import BoundaryLayers.Proofs.Regularity.Theorems

/-! The theorems on the layers near a rational direction: the cone formula with all terms of first order, the boundary
values of the Neumann layers, and the expansions with all derivatives in the phase. The laminate is an example. -/

public section

namespace BoundaryLayers

/-- The cone formula for the flux of the Dirichlet layers. -/
theorem ConeFormula.Dirichlet.proof : ConeFormula.Dirichlet.Stmt :=
  ConeFormula.Dirichlet.main

/-- The cone formula for the boundary values of the Neumann layers. -/
theorem ConeFormula.Neumann.proof : ConeFormula.Neumann.Stmt :=
  ConeFormula.Neumann.main

/-- The boundary values of the Neumann layers near a rational direction. -/
theorem ConeTrace.Neumann.proof : ConeTrace.Neumann.Stmt :=
  ConeTrace.Neumann.main

/-- Expansions of the kernels at the rational directions, with all derivatives in the phase. -/
theorem PointExpansion.Kernels.proof : PointExpansion.Kernels.Stmt :=
  PointExpansion.Kernels.main

/-- Expansions of the boundary flux and of the boundary values of the layers. -/
theorem PointExpansion.Layers.proof : PointExpansion.Layers.Stmt :=
  PointExpansion.Layers.main

/-- The homogenized Dirichlet datum of a laminate near the first coordinate vector. -/
theorem Laminate.Dirichlet.proof : Laminate.Dirichlet.Stmt :=
  Laminate.Dirichlet.of_inputs ConeFormula.Dirichlet.proof

/-- The homogenized Neumann data of a laminate near the first coordinate vector. -/
theorem Laminate.Neumann.proof : Laminate.Neumann.Stmt :=
  Laminate.Neumann.of_entries (LaminateCells.neumann_entries ConeFormula.Neumann.proof)

end BoundaryLayers
