/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Rate.Boundary
public import BoundaryLayers.Defs.Dio.Graph
public import BoundaryLayers.Defs.Cell.Torus

/-! From local boundary comparisons to the three averaged pairings. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff BigOperators Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §6.5, used by §6.4. For every point where the data formula is supplied,
the two unnormalized means are the indicated torus averages. The constant tensor
pairings with homogeneous adjoint tests then agree with those means. -/
def RateMeanIdentification.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χstar : Corrector d m) (φ : Field d m),
    SmoothNear (closure Ω.interior) φ →
    (∀ (g : BoundaryInput d (Fin m)) (gbar : Field d m),
      DirichletData Ω A H χstar g gbar →
      EqOn φ 0 (boundary Ω) →
      ∀ p ∈ boundary Ω, ∀ V, DirichletLayers A χstar (Ω.normal p) V →
        let n := Ω.normal p
        let Q := fun θ => normalBlock (adjoint A θ) n * normalSlope χstar V n θ
        let K := fun θ => vec ((Q θ).transpose.mulVec (fun β => g (p, θ) β))
        Integrable K (torus d) ∧ rateEffectiveD Ω H gbar p = average K ∧
        rateLimitD Ω H gbar φ p = inner ℝ (rateEffectiveD Ω H gbar p) (fderiv ℝ φ p n)) ∧
    (∀ (g : BoundaryInput d (NeumannIndex d m)) gbar,
      IsCorrector (adjoint A) χstar →
      NeumannData Ω A H χstar g gbar →
      (∀ x ∈ boundary Ω, conormal (adjoint (fun _ => H)) (Ω.normal x) φ x = 0) →
      ∀ p ∈ boundary Ω, ∀ V, NeumannLayers A H χstar (Ω.normal p) V →
        (∀ k, rateEffectiveN Ω gbar k p =
          average (neumannMeanIntegrand χstar V (Ω.normal p) (fun θ => g (p, θ)) k)) ∧
        rateLimitN Ω gbar φ p =
          ∑ k, inner ℝ (rateEffectiveN Ω gbar k p) (derivCoord k φ p))

/-- PROOF §6.4, used by the boundary rate. Summation of the five errors uses only
the weighted L² amplitude bound and the cover size tail. Constants depend on the
dimension, domain, loss, and the supplied cover and moment bounds. -/
def RatePatchSum.Stmt : Prop :=
  ∀ (d : ℕ) (δ α σ A W : ℝ) (N : ℕ),
    2 ≤ d → 0 < δ → δ < 1 / 4 → 0 < α → α < 1 → 0 < σ →
    0 < A → 0 < W → (3 / 2 : ℝ) * δ ≤ σ →
    lowDimensionalBase d - σ ≤ (1 - δ) * α / 2 →
    lowDimensionalBase d - σ ≤ (N : ℝ) * δ →
    ∃ C > 0, ∀ (S : Finset (Point d)) (a M : Point d → ℝ) (ε B : ℝ),
      ε ∈ Ioc 0 1 → 0 ≤ B →
      let h := ε ^ (1 - δ)
      (∀ x ∈ S, h ≤ a x ∧ a x ≤ A * Real.sqrt h ∧ 0 ≤ M x) →
      DioSizeTail S a h A →
      (∑ x ∈ S, ratePatchWeight ε (a x) ^ 2 * a x ^ (d - 1)) ≤
        W * ε ^ (min 1 ((d - 1 : ℕ) / (2 : ℝ)) - 3 * δ) →
      (∑ x ∈ S, a x ^ (d - 1) * M x ^ 2) ≤ B ^ 2 →
      (∑ x ∈ S, a x ^ (d - 1) * M x * ratePatchBudget ε (a x) δ α N) ≤
        C * ε ^ (lowDimensionalBase d - σ) * B

/-- PROOF §§6.1, 6.4 and 6.5. Sum the Dirichlet patch errors. Constants depend on the
domain, elliptic coefficients and cells, the loss and the indicated cover bounds.
The derivative order applies only to the fast variable. -/
def RateAverageDirichlet.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell δ σ A₁ W : ℝ)
    (B : ℕ) (J : ℕ → ℝ) (χ χstar : Corrector d m),
    2 ≤ d → 0 < m → Elliptic ell A → SmoothCoefficients A → HasCells A χ χstar H →
    0 < σ → 0 < δ → δ < 1 / 4 → 4 * δ ≤ σ → 0 < A₁ → 0 < W → 0 < B → (∀ j, 0 < J j) →
    ∃ k : ℕ, ∃ α ρ C : ℝ, 0 < α ∧ α < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < C ∧
      ∀ (ε D : ℝ) (g : BoundaryInput d (Fin m)) (gbar F φ : Field d m)
        (U : Corrector d m) (P : DioCoverData Ω univ (ε ^ (1 - δ)) A₁) ψ,
        ε ∈ Ioc 0 ρ → SmoothDatum g → RateDatumBound Ω k g D →
        DirichletData Ω A H χstar g gbar →
        (∀ᵐ x ∂surface Ω, ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
          ‖gbar x - gbar y‖ ≤ D * dist x y ^ α) →
        IsBdryCorrector Ω .dirichlet (adjoint A) (fun i j => (H j i).transpose) χstar ε U →
        RateBoundaryTests Ω H .dirichlet F φ ε δ A₁ W B J P ψ →
        let I := bdryDirichletIntegrand Ω (oscillating (adjoint A) ε) U
          (diagonalDatum g ε) φ
        let L := rateLimitD Ω H gbar φ
        Integrable I (surface Ω) ∧ Integrable L (surface Ω) ∧
        |(∫ x, I x ∂surface Ω) - (∫ x, L x ∂surface Ω)| ≤
          C * ε ^ (lowDimensionalBase d - σ) * D * normLp 2 (bulk Ω) F

/-- PROOF §§6.2, 6.4 and 6.5. Sum the first-order Neumann patch errors.
The constants have the Dirichlet dependencies and also use the adjoint flux potential. -/
def RateAverageNeumann.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell δ σ A₁ W : ℝ)
    (B : ℕ) (J : ℕ → ℝ) (χ χstar : Corrector d m) (Φ : FluxPotential d m),
    2 ≤ d → 0 < m → Elliptic ell A → SmoothCoefficients A → HasCells A χ χstar H →
    HasFluxPotential (adjoint A) (fun i j => (H j i).transpose) χstar Φ →
    0 < σ → 0 < δ → δ < 1 / 4 → 4 * δ ≤ σ → 0 < A₁ → 0 < W → 0 < B → (∀ j, 0 < J j) →
    ∃ k : ℕ, ∃ α ρ C : ℝ, 0 < α ∧ α < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < C ∧
      ∀ (ε D : ℝ) (g : BoundaryInput d (NeumannIndex d m)) gbar (F φ : Field d m)
        (U : Corrector d m) (P : DioCoverData Ω univ (ε ^ (1 - δ)) A₁) ψ,
        ε ∈ Ioc 0 ρ → SmoothDatum g → RateDatumBound Ω k g D →
        NeumannData Ω A H χstar g gbar →
        (∀ᵐ x ∂surface Ω, ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
          ‖gbar x - gbar y‖ ≤ D * dist x y ^ α) →
        IsBdryCorrector Ω .conormal (adjoint A) (fun i j => (H j i).transpose) χstar ε U →
        RateBoundaryTests Ω H .conormal F φ ε δ A₁ W B J P ψ →
        let I := fun x => inner ℝ (diagonalDatum g ε x) (bdryTangentialCorrected Ω U φ x)
        let L := rateLimitN Ω gbar φ
        Integrable I (surface Ω) ∧ Integrable L (surface Ω) ∧
        |(∫ x, I x ∂surface Ω) - (∫ x, L x ∂surface Ω)| ≤
          C * ε ^ (lowDimensionalBase d - σ) * D * normLp 2 (bulk Ω) F

/-- PROOF §§6.2 and 6.4. Average the zero-order pairing against the
surface-centered adjoint trace. Uses the same cover and loss as the first-order proof.
The constant uses the geometry, coefficients, derivative order, and cover bounds. -/
def RateAverageZeroOrder.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (H : Tensor d m) (ell δ σ A W : ℝ)
    (B : ℕ) (J : ℕ → ℝ),
    2 ≤ d → 0 < m → Elliptic ell (fun _ => H) →
    0 < δ → δ < 1 / 4 → 0 < σ → (3 / 2 : ℝ) * δ ≤ σ →
    0 < A → 0 < W → 0 < B → (∀ j, 0 < J j) →
    ∃ k : ℕ, ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < C ∧
      ∀ (ε D : ℝ) (g₀ : BoundaryInput d (Fin m)) (F φ : Field d m)
        (P : DioCoverData Ω univ (ε ^ (1 - δ)) A) ψ,
        ε ∈ Ioc 0 ρ → SmoothDatum g₀ → RateDatumBound Ω k g₀ D →
        RateBoundaryTests Ω H .conormal F φ ε δ A W B J P ψ →
        let I := fun x => inner ℝ (diagonalDatum g₀ ε x) (centerSurface Ω φ x)
        let L := fun x => inner ℝ (centeredAverageLoad Ω g₀ x) (φ x)
        Integrable I (surface Ω) ∧ Integrable L (surface Ω) ∧
        |(∫ x, I x ∂surface Ω) - (∫ x, L x ∂surface Ω)| ≤
          C * ε ^ (lowDimensionalBase d - σ) * D * normLp 2 (bulk Ω) F

end BoundaryLayers
