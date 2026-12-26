/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Convergence

/-! Dirichlet and Neumann homogenization in SZ16. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

/-- SZ16, Theorem 1.2: a derivative order k ≥ 1 depending only on d gives uniform data bounds in W^{1,q} for 1 ≤ q
< d − 1, and in the plane in W^{s,1} for 0 < s < 1. Constants may depend on the domain. The statement asserts
cells, effective Dirichlet data and unique solutions, and L² rates with base 1/4 or 1/2 in dimensions two or three,
for any positive loss and 0 < ε < 1. The planar quantitative fractional clause extends AKMP, Remark 6.5. Strict
convexity is read as positive boundary curvature. -/
def SZ16.Theorem12.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 0 < m →
    DirichletSobolevEstimate d m k ∧ DirichletFractionalEstimate d m k ∧
    ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m) (g : BoundaryInput d (Fin m)),
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g →
      ∃ χ χstar H gbar, HasCells A χ χstar H ∧
        DirichletData Ω A H χstar g gbar ∧ DirichletProblems Ω A H g gbar ∧
        LowDimensionalRate Ω A H g gbar

/-- SZ16, Theorem 1.1 in d ≥ 3: a derivative order k ≥ 1 depending only on d gives uniform W^{1,q} bounds for 1 ≤ q
< d − 1, with domain-dependent constants. The effective Neumann array uses the corrected matrix order in (6.9).
Cells, existence and uniqueness of normalized solutions and the L² rate ε^(1/2−σ) for 0 < σ < 1/2 and 0 < ε < 1 are
asserted after subtracting the surface means of the zero-order loads to ensure compatibility. Strict convexity is
read as positive boundary curvature. -/
def SZ16.Theorem11.Stmt : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 0 < m →
    NeumannSobolevEstimate d m k ∧
    ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
      (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
      Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
      HasCenteringInputs Ω g0 ∧
      ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
        NeumannProblems Ω A H g (centeredOscillatingLoad Ω g0)
          (centeredAverageLoad Ω g0) gbar (Ioo 0 1) ∧
        NeumannRate Ω A H g (centeredOscillatingLoad Ω g0)
          (centeredAverageLoad Ω g0) gbar (1 / 2)

/-- The solution and rate clauses of SZ16, Theorem 1.1 for d ≥ 3, using the corrected effective array (6.9) and the
original loads. Compatibility is assumed at each 0 < ε < 1 and for the limit load. Cells and normalized solutions
exist, with uniqueness and L² error bounded by C ε^(1/2−σ) for 0 < σ < 1/2. The separate regularity estimate is in
SZ16.Theorem11.Stmt. The domain has positive curvature; the rate constant may depend on it. -/
def SZ16.Theorem11Compatible.Stmt : Prop :=
  ∀ (d m : ℕ), 3 ≤ d → 0 < m →
  ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m)
    (g0 : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
    Elliptic ell A → SmoothCoefficients A → SmoothDatum g0 → SmoothDatum g →
    CompatibleOscillatingFlux Ω g0 →
    ∃ χ χstar H gbar, HasCells A χ χstar H ∧ NeumannData Ω A H χstar g gbar ∧
      NeumannProblems Ω A H g (diagonalDatum g0) (averageFlux g0) gbar (Ioo 0 1) ∧
      NeumannRate Ω A H g (diagonalDatum g0) (averageFlux g0) gbar (1 / 2)

/-- SZ16, Theorem 9.1: in d ≥ 3, cells, skew flux potentials, second cell correctors and positive rate and flux-
bound constants can be fixed before the smooth compatible source and conormal data. The leading and boundary-layer
solutions have zero volume mean. The layer solves (9.3) with the third-order cell source and an integrable L^q
conormal for 1 < q < d − 1. The corrected L² error is bounded as in (9.2) for 0 < σ < 1/2 and 0 < ε < 1. Existence
and uniqueness in the stated solution classes are included. Strict convexity means positive boundary curvature.
Compatibility is the vanishing sum of the volume and outward conormal integrals. -/
def SZ16.Theorem91.Stmt : Prop :=
  ∀ (d m : ℕ), 3 ≤ d → 0 < m → ∀ (Ω : Domain d) (ell : ℝ) (A : Coeff d m),
    Elliptic ell A → SmoothCoefficients A →
    ∃ χ χstar H Φ ψ, ∃ C K : ℝ → ℝ,
      HasCells A χ χstar H ∧ HasFluxPotential A H χ Φ ∧ HasSecondCorrectors A H χ ψ ∧
      (∀ k i l α β, Integrable (thirdOrderIntegrand A χ Φ ψ k i l α β) (torus d)) ∧
      (∀ σ ∈ Ioo (0 : ℝ) (1 / 2), 0 < C σ) ∧
      (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1), 0 < K q) ∧
      ∀ F g : Field d m,
        SmoothNear (closure Ω.interior) F → SmoothNear (boundary Ω) g →
        NeumannCompatibility Ω F g →
        (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ u, ClassicalNeumann Ω (oscillating A ε) F g u ∧
          ∀ v, ClassicalNeumann Ω (oscillating A ε) F g v → EqOn v u (closure Ω.interior)) ∧
        ∃ u₀ gstar vbl, ClassicalNeumann Ω (fun _ => H) F g u₀ ∧
          (∀ v, ClassicalNeumann Ω (fun _ => H) F g v → EqOn v u₀ (closure Ω.interior)) ∧
          (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1),
            LpBound q (surface Ω) gstar (K q * smoothWInfty Ω 2 u₀)) ∧
          Integrable gstar (surface Ω) ∧
          WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u₀)
            (fluxPairing Ω gstar) vbl ∧
          (∀ v, WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u₀)
            (fluxPairing Ω gstar) v → v =ᵐ[bulk Ω] vbl) ∧
          HigherRate Ω A χ C F g u₀ vbl

end BoundaryLayers
