/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Convergence

/-! Dirichlet homogenization in AKMP, Theorem 1. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

/-- AKMP, Theorem 1: existence of cell objects, bounded effective Dirichlet data and unique solutions, fractional
W^{s,1} regularity for 0 < s < 2/3 in the plane and weak L^{2(d−1)/3} tangential gradient above it. The powered L^q
error for real q ≥ 2 has base 1/3, 2/3 or 1 in dimensions two, three or higher, with any positive loss and 0 < ε ≤
1. The proof uses the inward tangent half-space and the operator tensor for coercivity, as well as the explicit
data formula (6.13). -/
def AKMP.Theorem11.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (ell : ℝ), ell < 1 → ∀ (Ω : Domain d) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧
      DirichletData Ω A H χstar g gbar ∧ DirichletProblems Ω A H g gbar ∧
      (d = 2 → ∀ s : ℝ, 0 < s → s < 2 / 3 → BoundaryWsOne Ω s gbar) ∧
      (2 < d → ∃ G, TangentialGradient Ω gbar G ∧ WeakLp (2 * ((d : ℝ) - 1) / 3)
        (surface Ω) G) ∧
      DirichletRate Ω A H g gbar (akmpBase d)

end BoundaryLayers
