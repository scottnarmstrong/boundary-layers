/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Convergence

/-! Regularity of effective boundary data in SZ17 and its Hölder consequences. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

/-- SZ17, Theorem 1.1: for d ≥ 2 and every real p > 1, a derivative order k > 1 depends only on d,p, and the
W^{1,p} bound (1.8) holds uniformly for admissible coefficients and data with the stated coefficient bound. The
constant may also depend on the domain. Cells, effective Dirichlet data using the primal normal inverse in (2.13),
and unique solutions exist, with the same datum in W^{1,p} for every p > 1. The domain is bounded with positive
boundary curvature. -/
def SZ17.Theorem11.Stmt : Prop :=
  (∀ (d : ℕ) (p : ℝ), 2 ≤ d → 1 < p → ∃ k : ℕ, 1 < k ∧
    ∀ m : ℕ, 0 < m → SZ17SobolevEstimate (Fin m) d m (DirichletData) p k) ∧
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (f : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum f →
    ∃ χ χstar H fbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar f fbar ∧
      DirichletProblems Ω A H f fbar ∧
      ∀ p : ℝ, 1 < p → ∃ B, BoundaryWOneBound Ω p fbar B

/-- SZ17, Theorem 1.2: for d ≥ 2 and every real p > 1, a derivative order k > 1 depends only on d,p, and the
W^{1,p} bound (1.9) holds uniformly for admissible coefficients and data with the stated coefficient bound. The
constant may also depend on the domain. Cells, effective arrays with the corrected matrix order in (3.6), and
unique normalized solutions with zero zero-order load exist for 0 < ε ≤ 1. The same array belongs to W^{1,p} for
every p > 1. Combined.NeumannRate gives convergence also in the plane. The domain is bounded with positive boundary
curvature. -/
def SZ17.Theorem12.Stmt : Prop :=
  (∀ (d : ℕ) (p : ℝ), 2 ≤ d → 1 < p → ∃ k : ℕ, 1 < k ∧
    ∀ m : ℕ, 0 < m →
      SZ17SobolevEstimate (NeumannIndex d m) d m NeumannData p k) ∧
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g 0 0 gbar (Ioc 0 1) ∧
      ∀ p : ℝ, 1 < p → ∃ B, BoundaryWOneBound Ω p gbar B

/-- The Hölder consequence of SZ17, Theorem 1.1: in d ≥ 2 the cells and bounded effective Dirichlet datum with
corrected primal normal inverse exist, and a single surface-almost-everywhere representative satisfies a Hölder
bound at each order 0 < α < 1. The domain has positive curvature. -/
def SZ17.HolderDirichlet.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (f : BoundaryInput d (Fin m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum f →
    ∃ χ χstar H fbar, HasCells A χ χstar H ∧ DirichletData Ω A H χstar f fbar ∧
      HolderRepresentative Ω fbar

/-- The Hölder consequence of SZ17, Theorem 1.2: in d ≥ 2 the cells and bounded effective Neumann array with
corrected matrix order exist, and a single surface-almost-everywhere representative satisfies a Hölder bound at
each order 0 < α < 1. The domain has positive curvature. -/
def SZ17.HolderNeumann.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      HolderRepresentative Ω gbar

end BoundaryLayers
