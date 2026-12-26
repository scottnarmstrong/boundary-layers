/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Expansion

/-! Variational flux estimates and boundary trace of the first-order expansion. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §§5 and 5.2. Whole-space H¹ approximation used after extending a
smooth domain field. Both the function and supplied weak gradient are approximated. -/
def BdryWholeH1Approx.Stmt : Prop :=
  ∀ {d m : ℕ} (V : Field d m) (W : FluxField d m),
    HasWeakGradientOn univ V W →
    ∀ δ > 0, ∃ v : Field d m, EnergyTest .conormal univ v ∧
      MemLp v 2 volume ∧ MemLp (gradVec v) 2 volume ∧
      normLp 2 volume (v - V) + normLp 2 volume (gradVec v - W) < δ

/-- PROOF §5, used in §§5.1–5.3. Each row is the convolution of an H¹ extension.
The constant depends on the domain, dimensions and homogenized tensor and ellipticity. -/
def BdrySmoothGradient.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (H : Tensor d m) (ell₀ : ℝ),
    2 ≤ d → Elliptic ell₀ (fun _ => H) →
    ∃ C > 0, ∀ (ε : ℝ) (bc : BoundaryCondition) (F u₀ : Field d m),
      0 < ε → ε ≤ 1 → SmoothNear (closure Ω.interior) F →
      BdryTestSolution Ω bc (fun _ => H) F u₀ →
      MemLp F 2 (bulk Ω) ∧ ∃ f : FluxField d m,
        (∀ i, ∃ (E : Field d m) (DE : FluxField d m),
          HasWeakGradientOn univ E DE ∧ EqOn E (derivCoord i u₀) Ω.interior ∧
          (∀ x, Integrable (fun y => bdryMollifier d ε (x - y) • E y)) ∧
          fluxRow f i = bdryMollify ε E) ∧
        BdrySmoothingBounds Ω ε (C * normLp 2 (bulk Ω) F) u₀ f

/-- PROOF §5, used in §§5.1–5.3. Exact weak and strong residuals, including the
conormal lifting. The signs follow the negative-divergence operator convention. -/
def BdryExpansionEquation.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χ U : Corrector d m) (ε : ℝ) (bc : BoundaryCondition) (F u u₀ : Field d m)
    (f : FluxField d m),
    2 ≤ d → SmoothCoefficients A → BdryExpansionProblem Ω bc A H χ U ε F u u₀ →
    ContDiff ℝ ∞ f →
    let w := bdryExpansion u u₀ U f
    let G := bdryResidual A H ε U u₀ f
    let R := G - bdryApply (bdryFluxDefect A H U ε) f
    SmoothNear (closure Ω.interior) w ∧ SmoothNear (closure Ω.interior) G ∧
    SmoothNear (closure Ω.interior) (bdryResidualSource A H ε U f) ∧
    EqOn (ellipticOp (oscillating A ε) w)
      (bdryResidualSource A H ε U f - fluxDiv G) Ω.interior ∧
    HasBoundaryCondition bc (boundary Ω) Ω.normal (oscillating A ε) w
      (match bc with | .dirichlet => 0 | .conormal => normalFlux Ω.normal G) ∧
    ∀ v : Field d m, SmoothNear (closure Ω.interior) v →
      (bc = .dirichlet → EqOn v 0 (boundary Ω)) →
      let lhs := gradientPair (oscillating A ε) (gradVec w) (gradVec v)
      let rhs := fun x => inner ℝ (R x) (gradVec v x)
      Integrable lhs (bulk Ω) ∧ Integrable rhs (bulk Ω) ∧
        (∫ x, lhs x ∂bulk Ω) = ∫ x, rhs x ∂bulk Ω

/-- PROOF §5.1, used in the energy estimate. The constant depends on the fixed domain,
dimensions, ellipticity and finite coefficient, cell and flux potential seminorms. -/
def BdryDirichletFluxTest.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m), 0 < ε → ε ≤ 1 →
      IsBdryCorrector Ω .dirichlet A H χ ε U →
      ∀ (k : Fin d) (β : Fin m) (a : Point d → ℝ) (v : Field d m),
        SmoothNear (closure Ω.interior) a → SmoothNear (closure Ω.interior) v →
        EqOn v 0 (boundary Ω) →
        let I := fun x => a x * inner ℝ (bdryFluxDefect A H U ε k β x) (gradVec v x)
        Integrable I (bulk Ω) ∧
          |∫ x, I x ∂bulk Ω| ≤ C * ε * normLp 2 (bulk Ω) (fderiv ℝ a) *
            normLp 2 (bulk Ω) (gradVec v)

/-- PROOF §5.2, used in the energy estimate. The constant depends on the fixed domain,
dimensions, ellipticity and finite coefficient, cell and flux potential seminorms. -/
def BdryNeumannFluxTest.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m), 0 < ε → ε ≤ 1 →
      IsBdryCorrector Ω .conormal A H χ ε U →
      ∀ (k : Fin d) (β : Fin m) (a : Point d → ℝ) (v : Field d m),
        ContDiff ℝ ∞ a → MemLp (fderiv ℝ a) 2 volume →
        SmoothNear (closure Ω.interior) v →
        let I := fun x => a x * inner ℝ (bdryFluxDefect A H U ε k β x) (gradVec v x)
        Integrable I (bulk Ω) ∧
          |∫ x, I x ∂bulk Ω| ≤ C * ε * (bdryLog ε) ^ 2 *
            normLp 2 volume (fderiv ℝ a) * normLp 2 (bulk Ω) (gradVec v)

/-- PROOF §5.3, used in the rescaled H² estimate. The constant depends on the fixed
domain, dimensions, ellipticity and finite coefficient, cell and potential seminorms.
The smoothing bound is quantified after the constant. -/
def BdryResidualBounds.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell ell₀ : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector A χ → HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε M : ℝ) (bc : BoundaryCondition) (U : Corrector d m)
      (F u u₀ : Field d m) (f : FluxField d m),
      BdryExpansionProblem Ω bc A H χ U ε F u u₀ →
      BdrySmoothingBounds Ω ε M u₀ f →
      let G := bdryResidual A H ε U u₀ f
      let B := C * bdryLog ε * (M + normLp 2 (bulk Ω) F)
      LpBound 2 (bulk Ω) G (ε * B) ∧ LpBound 2 (bulk Ω) (fderiv ℝ G) B ∧
        LpBound 2 (bulk Ω) (bdryResidualSource A H ε U f) B

/-- PROOF §§5.1–5.2, used by §5.3. Energy estimate for either boundary condition.
The constant depends on the domain, dimensions, ellipticity and finite coefficient,
cell and flux potential seminorms. -/
def BdryExpansionEnergy.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell ell₀ : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector A χ → HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε M : ℝ) (bc : BoundaryCondition) (U : Corrector d m)
      (F u u₀ : Field d m) (f : FluxField d m),
      BdryExpansionProblem Ω bc A H χ U ε F u u₀ →
      BdrySmoothingBounds Ω ε M u₀ f →
      LpBound 2 (bulk Ω) (gradVec (bdryExpansion u u₀ U f))
        (C * ε * (bdryLog ε) ^ 2 * (M + normLp 2 (bulk Ω) F))

/-- PROOF §5.3, used in §§6.1–6.2. The microscopic H² estimate and the full
gradient trace, which can in particular be contracted with tangential directions.
The constant depends on the fixed domain, dimensions, ellipticity and finite
coefficient, cell and flux potential seminorms. -/
def BdryExpansionTrace.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell ell₀ : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector A χ → HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε M : ℝ) (bc : BoundaryCondition) (U : Corrector d m)
      (F u u₀ : Field d m) (f : FluxField d m),
      BdryExpansionProblem Ω bc A H χ U ε F u u₀ →
      BdrySmoothingBounds Ω ε M u₀ f →
      let w := bdryExpansion u u₀ U f
      let B := C * (bdryLog ε) ^ 2 * (M + normLp 2 (bulk Ω) F)
      LpBound 2 (bulk Ω) (hessian w) B ∧
      LpBound 2 (surface Ω) (gradVec u - bdryApply (fun k β => gradVec (U k β))
        (gradVec u₀)) (Real.sqrt ε * B)

end BoundaryLayers
