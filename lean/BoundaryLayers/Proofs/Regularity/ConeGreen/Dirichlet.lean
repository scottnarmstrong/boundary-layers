/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
import BoundaryLayers.Proofs.Regularity.ConeGreen.CanonicalGreenLimit
import all BoundaryLayers.Proofs.Regularity.ConeGreen.DirichletAssembly

/-! The full Dirichlet cone expansion. -/

open Filter
open scoped Topology

namespace BoundaryLayers.ConeGreen

private theorem dirichlet_green_convergence : DirichletGreenConvergence := by
  intro D m ell A f f' v v' k L x y hA he hL hac hk hf hf' hv hv' hx hy ω _ _ z w hStates
  obtain ⟨h₁, h₂, hG⟩ := canonical_dirichlet_green_limit L hA he hL hac hk.1 hf hf' hv hv' x y hx hy ω
  have hR := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).comp (tendsto_add_atTop_nat 1)
  refine (hG.comp hR).congr' ?_
  filter_upwards [hStates] with i hi
  exact (finite_green_integral_eq (RationalLimit.direction_norm hk.1) hi.1 hi.2 ω
    (h₁ (2 ^ (i + 1))) (h₂ (2 ^ (i + 1)))).symm

end BoundaryLayers.ConeGreen

namespace BoundaryLayers

public theorem ConeFormula.Dirichlet.main : ConeFormula.Dirichlet.Stmt :=
  ConeGreen.assemble_dirichlet ConeGreen.dirichlet_green_convergence

end BoundaryLayers
