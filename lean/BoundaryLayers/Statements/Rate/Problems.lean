/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Rate.Boundary

/-! Solvability and compatibility in the main solution classes. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§6.1 and 6.5. Smooth Dirichlet solvability in the named main class. -/
def RateClassicalDirichlet.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ) (g : Field d m),
    2 ≤ d → Elliptic ell A → SmoothCoeffNear (closure Ω.interior) A →
    SmoothNear (boundary Ω) g →
    ∃ u, ClassicalDirichlet Ω A g u ∧
      ∀ v, ClassicalDirichlet Ω A g v → EqOn v u (closure Ω.interior)

/-- PROOF §§6.2 and 8.1. Smooth compatibility and volume-mean normalization in
the main Neumann class. The boundary load is smooth near the boundary. -/
def RateClassicalNeumann.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ) (F g : Field d m),
    2 ≤ d → Elliptic ell A → SmoothCoeffNear (closure Ω.interior) A →
    SmoothNear (closure Ω.interior) F → SmoothNear (boundary Ω) g →
    NeumannCompatibility Ω F g →
    ∃ u, ClassicalNeumann Ω A F g u ∧
      ∀ v, ClassicalNeumann Ω A F g v → EqOn v u (closure Ω.interior)

/-- PROOF §§3.2 and 6.5. Bounded Dirichlet solutions by transposition.
The norm constant depends on the domain and the elliptic constant tensor. -/
def RateBoundedDirichlet.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (H : Tensor d m) (ell : ℝ),
    2 ≤ d → Elliptic ell (fun _ => H) → ∃ C > 0,
    ∀ g : Field d m, MemLp g ⊤ (surface Ω) →
      (∃ u, BoundedDirichlet Ω H g u ∧
        ∀ v, BoundedDirichlet Ω H g v → v =ᵐ[bulk Ω] u) ∧
      ∀ u, BoundedDirichlet Ω H g u →
        lpNorm u ⊤ (bulk Ω) ≤ C * lpNorm g ⊤ (surface Ω)

/-- PROOF §§1.2, 6.5 and 8.3, used for uniqueness in the main weak Neumann
class. Smooth functions on the closed convex domain are dense in weak H¹. -/
def RateSmoothHOneDense.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (u : Field d m) (W : FluxField d m),
    2 ≤ d → HasWeakGradientOn Ω.interior u W →
    ∃ v : ℕ → Field d m,
      (∀ j, ContDiff ℝ ∞ (v j) ∧ MemLp (v j) 2 (bulk Ω) ∧
        MemLp (gradVec (v j)) 2 (bulk Ω)) ∧
      Filter.Tendsto (fun j => normLp 2 (bulk Ω) (v j - u)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun j => normLp 2 (bulk Ω) (gradVec (v j) - W)) Filter.atTop (nhds 0)

/-- PROOF §§6.2, 6.5 and 8.3. Uniqueness of the normalized energy solution
with the same weak load. -/
def RateWeakNeumannUnique.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (H : Tensor d m) (ell : ℝ),
    2 ≤ d → Elliptic ell (fun _ => H) →
    ∀ (F u v : Field d m) (b : Field d m → ℝ),
      WeakNeumann Ω H F b u → WeakNeumann Ω H F b v → u =ᵐ[bulk Ω] v

/-- PROOF §§6.5 and 8.3. A boundary primitive with a surface L² gradient and an L²
zeroth-order flux gives a bounded, compatible energy load. -/
def RateWeakNeumannSolve.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (H : Tensor d m) (ell : ℝ),
    2 ≤ d → Elliptic ell (fun _ => H) →
    ∀ (F q : Field d m) (g : Point d → Vec (NeumannIndex d m)) (B : ℝ),
      MemLp F 2 (bulk Ω) → MemLp q 2 (surface Ω) →
      NeumannCompatibility Ω F q → BoundaryWOneBound Ω 2 g B →
      ∃ u, WeakNeumann Ω H F (neumannBoundary Ω q g) u

/-- PROOF §§6.2 and 6.5. Integrability and compatibility of the centered loads,
and smoothness of the microscopic conormal datum. The norm constant uses the domain. -/
def RateCenteredLoads.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ (g₀ : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m)),
      SmoothDatum g₀ → SmoothDatum g →
      HasCenteringInputs Ω g₀ ∧
      NeumannCompatibility Ω 0 (centeredAverageLoad Ω g₀) ∧
      MemLp (centeredAverageLoad Ω g₀) ⊤ (surface Ω) ∧
      (∀ B, RateDatumBound Ω 0 g₀ B →
        lpNorm (centeredAverageLoad Ω g₀) ⊤ (surface Ω) ≤ C * B) ∧
      ∀ ε > 0,
        let q := centeredOscillatingLoad Ω g₀ ε
        let r := oscillatingFlux Ω g q ε
        SmoothNear (closure Ω.interior) (diagonalDatum g ε) ∧
        SmoothNear (closure Ω.interior) (diagonalDatum g₀ ε) ∧
        SmoothNear (boundary Ω) q ∧ SmoothNear (boundary Ω) r ∧
        NeumannCompatibility Ω 0 r ∧ Integrable q (surface Ω) ∧
        MemLp q ⊤ (surface Ω) ∧
        ∀ B, RateDatumBound Ω 0 g₀ B → lpNorm q ⊤ (surface Ω) ≤ C * B

/-- PROOF §§6.4 and 8.1. Smooth periodic data admit finite bounds on the
specified derivatives. Used to specialize the quantitative first-order rates. -/
def RateDatumFinite.Stmt : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] (Ω : Domain d) (k : ℕ) (g : BoundaryInput d ι),
    SmoothDatum g → ∃ B > 0, RateDatumBound Ω k g B

/-- PROOF §§6.1, 6.4 and 6.5. The microscopic Dirichlet family and its limit
are bounded uniformly by the input size. The constant only uses the fixed
domain, coefficients, ellipticity, and the cells. The test is positive-scale. -/
def RateDirichletSup.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (ell : ℝ) (χ χstar : Corrector d m),
    2 ≤ d → 0 < m → Elliptic ell A → SmoothCoefficients A → HasCells A χ χstar H →
    ∃ C > 0, ∀ (g : BoundaryInput d (Fin m)) (B : ℝ) (gbar u₀ : Field d m),
      SmoothDatum g → RateDatumBound Ω 0 g B → DirichletData Ω A H χstar g gbar →
      BoundedDirichlet Ω H gbar u₀ →
      lpNorm u₀ ⊤ (bulk Ω) ≤ C * B ∧
      ∀ (ε : ℝ) (u : Field d m), 0 < ε →
        ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u →
        MemLp u ⊤ (bulk Ω) ∧ lpNorm u ⊤ (bulk Ω) ≤ C * B

/-- PROOF §§6.4 and 8.3, and assembly of the quantitative data estimates. Smooth
coefficients admit a finite bound of any fixed order on the fundamental cell. -/
def RateCoefficientFinite.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (k : ℕ), SmoothCoefficients A →
    ∃ M > 0, CoefficientBound k M A

end BoundaryLayers
