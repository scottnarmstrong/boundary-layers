/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.AKMP
public import BoundaryLayers.Statements.Main.SZ16

/-! Combined boundary layer convergence rates. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

/-- The Dirichlet rates of AKMP, Theorem 1 and Remark 1.1, combined with SZ16, Theorem 1.2: cells, effective data,
unique solutions and powered L^q error for q ≥ 2 with base 1/2 in the plane and 1 otherwise, any positive loss and
0 < ε ≤ 1. The data use inward layers and the operator convention for coercivity. The domain satisfies the uniform
curvature bound. -/
def Combined.DirichletRate.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar g gbar ∧
      DirichletProblems Ω A H g gbar ∧ DirichletRate Ω A H g gbar (optimalBase d)

/-- Centered Neumann homogenization in all d ≥ 2, with cells, effective arrays and unique normalized solutions. For
base 1/4 in the plane and 1/2 above it, the L² error is bounded by C ε^(base−σ) for 0 < σ < base and 0 < ε < 1.
SZ16, Theorem 1.1 gives the higher-dimensional rate; PROOF §6.4 extends it to the plane. The zero-order loads have
their surface means removed and the effective matrix order in (6.9) is corrected. The domain has positive curvature
and the rate constant may depend on it. -/
def Combined.NeumannRate.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
    (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
    HasCenteringInputs Ω g0 ∧
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g (centeredOscillatingLoad Ω g0)
        (centeredAverageLoad Ω g0) gbar (Ioo 0 1) ∧
      NeumannRate Ω A H g (centeredOscillatingLoad Ω g0)
        (centeredAverageLoad Ω g0) gbar (lowDimensionalBase d)

end BoundaryLayers
