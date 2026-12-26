/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Duality

/-! Boundary duality identities and their errors before averaging. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §6.1, used in the Dirichlet duality estimate in §6.4. The boundary
term has the adjoint coefficient and a negative outward conormal. -/
def BdryDirichletDuality.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (g u F φ : Field d m),
    2 ≤ d → SmoothCoeffNear (closure Ω.interior) A →
    SmoothNear (closure Ω.interior) F →
    ClassicalDirichlet Ω A g u → BdryTestSolution Ω .dirichlet (adjoint A) F φ →
    let I := fun x => inner ℝ (u x) (F x)
    let J := fun x => inner ℝ (g x) (conormal (adjoint A) (Ω.normal x) φ x)
    MemLp g 2 (surface Ω) ∧ Integrable I (bulk Ω) ∧ Integrable J (surface Ω) ∧
      (∫ x, I x ∂bulk Ω) = -(∫ x, J x ∂surface Ω)

/-- PROOF §6.2, used in the Neumann duality estimate in §6.4.
Pair the zeroth-order datum with the surface-centered adjoint trace. -/
def BdryNeumannDuality.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (g₀ u F φ : Field d m)
    (g : Point d → Vec (NeumannIndex d m)),
    2 ≤ d → SmoothCoeffNear (closure Ω.interior) A →
    SmoothNear (closure Ω.interior) F → SmoothNear (boundary Ω) g →
    SmoothNear (boundary Ω) g₀ →
    ClassicalNeumann Ω A 0 (centerSurface Ω g₀ + TangentialDatum Ω g) u →
    BdryTestSolution Ω .conormal (adjoint A) F φ →
    let I := fun x => inner ℝ (u x) (F x)
    let J := fun x => inner ℝ (g x) (bdryTangentialArray Ω φ x)
    let K := fun x => inner ℝ (g₀ x) (centerSurface Ω φ x)
    MemLp g 2 (surface Ω) ∧ MemLp g₀ 2 (surface Ω) ∧
      Integrable I (bulk Ω) ∧ Integrable J (surface Ω) ∧ Integrable K (surface Ω) ∧
      (∫ x, I x ∂bulk Ω) = -(∫ x, J x ∂surface Ω) + ∫ x, K x ∂surface Ω

/-- PROOF §§6.1 and 6.4. Dirichlet reduction to the conormal factor, before averaging.
The constant depends on the fixed domain, dimensions, ellipticity and finite
coefficient, adjoint cell and flux potential seminorms. The data norms are explicit. -/
def BdryDirichletDualityError.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell ell₀ : ℝ)
    (χ : Corrector d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector (adjoint A) χ →
    HasFluxPotential (adjoint A) (fun i j => (H j i).transpose) χ Φ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m) (g u F φ φ₀ : Field d m),
      ClassicalDirichlet Ω (oscillating A ε) g u →
      BdryExpansionProblem Ω .dirichlet (adjoint A) (fun i j => (H j i).transpose)
        χ U ε F φ φ₀ →
      let I := fun x => inner ℝ (u x) (F x)
      let J := bdryDirichletIntegrand Ω (oscillating (adjoint A) ε) U g φ₀
      Integrable I (bulk Ω) ∧ Integrable J (surface Ω) ∧
      |(∫ x, I x ∂bulk Ω) + ∫ x, J x ∂surface Ω| ≤
        C * Real.sqrt ε * (bdryLog ε) ^ 2 * normLp 2 (surface Ω) g * normLp 2 (bulk Ω) F

/-- PROOF §§5.3 and 6.2, used in the Neumann duality error. Tangential form of the
gradient trace estimate. The constant has the dependencies of the expansion trace. -/
def BdryTangentialTrace.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell ell₀ : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector A χ → HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m) (F u u₀ : Field d m),
      BdryExpansionProblem Ω .conormal A H χ U ε F u u₀ →
      LpBound 2 (surface Ω) (bdryTangentialArray Ω u - bdryTangentialCorrected Ω U u₀)
        (C * Real.sqrt ε * (bdryLog ε) ^ 2 * normLp 2 (bulk Ω) F)

/-- PROOF §§6.2 and 6.4. Neumann reduction before averaging, with separate data
norms for the derivative and zeroth-order pairings. The constant depends on the fixed
domain, dimensions, ellipticity and finite coefficient, adjoint cell and potential
seminorms. -/
def BdryNeumannDualityError.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell ell₀ : ℝ)
    (χ : Corrector d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → Elliptic ell₀ (fun _ => H) → SmoothCoefficients A →
    IsCorrector (adjoint A) χ →
    HasFluxPotential (adjoint A) (fun i j => (H j i).transpose) χ Φ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m) (g₀ u F φ φ₀ : Field d m)
      (g : Point d → Vec (NeumannIndex d m)),
      SmoothNear (boundary Ω) g → SmoothNear (boundary Ω) g₀ →
      ClassicalNeumann Ω (oscillating A ε) 0 (centerSurface Ω g₀ + TangentialDatum Ω g) u →
      BdryExpansionProblem Ω .conormal (adjoint A) (fun i j => (H j i).transpose)
        χ U ε F φ φ₀ →
      let I := fun x => inner ℝ (u x) (F x)
      let J := fun x => inner ℝ (g x) (bdryTangentialCorrected Ω U φ₀ x)
      let K := fun x => inner ℝ (g₀ x) (centerSurface Ω φ₀ x)
      Integrable I (bulk Ω) ∧ Integrable J (surface Ω) ∧ Integrable K (surface Ω) ∧
      |(∫ x, I x ∂bulk Ω) + (∫ x, J x ∂surface Ω) - ∫ x, K x ∂surface Ω| ≤
        C * Real.sqrt ε * ((bdryLog ε) ^ 2 * normLp 2 (surface Ω) g +
          normLp 2 (surface Ω) g₀) * normLp 2 (bulk Ω) F

end BoundaryLayers
