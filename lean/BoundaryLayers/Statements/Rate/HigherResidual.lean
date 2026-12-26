/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Rate.Higher

/-! Flux identity, normalization, and the two small energy loads. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §8.1, used in §8.3. Strong residual and its conormal with the same three
natural fluxes. The first term is purely tangential, by skew symmetry. -/
def RateHigherResidual.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (Φ : FluxPotential d m) (ψ : SecondCorrector d m),
    3 ≤ d → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ → HasSecondCorrectors A H χ ψ →
    ∀ (ε : ℝ), 0 < ε → ∀ (F g u u₀ : Field d m),
      ClassicalNeumann Ω (oscillating A ε) F g u →
      ClassicalNeumann Ω (fun _ => H) F g u₀ →
      let w := fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x -
        ε ^ 2 • rateSecondOrderTerm ψ ε u₀ x
      let G := ε • rateHigherMeanFlux A χ Φ ψ u₀ +
        ε • rateHigherOscFlux A χ Φ ψ ε u₀ - ε ^ 2 • rateHigherLastFlux A ψ ε u₀
      SmoothNear (closure Ω.interior) w ∧ Integrable w (bulk Ω) ∧
      SmoothNear (closure Ω.interior) G ∧
      EqOn (ellipticOp (oscillating A ε) w) (-fluxDiv G) Ω.interior ∧
      EqOn (fun x => conormal (oscillating A ε) (Ω.normal x) w x)
        (ε • (oscillatingFlux Ω (rateHigherPrimitive Φ u₀) 0 ε) + normalFlux Ω.normal G)
        (boundary Ω)

/-- PROOF §8.1, used in §8.3. Solve for the two small natural fluxes and
decompose the normalized residual into its four compatible pieces. -/
def RateHigherSplit.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell : ℝ)
    (χ : Corrector d m) (Φ : FluxPotential d m) (ψ : SecondCorrector d m),
    3 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ → HasSecondCorrectors A H χ ψ →
    ∀ (ε : ℝ) (F g u u₀ v₁ v₂ : Field d m), ε ∈ Ioc 0 1 →
      ClassicalNeumann Ω (oscillating A ε) F g u →
      ClassicalNeumann Ω (fun _ => H) F g u₀ →
      ClassicalNeumann Ω (oscillating A ε) 0
        (oscillatingFlux Ω (rateHigherPrimitive Φ u₀) 0 ε) v₁ →
      RateNaturalNeumann Ω (oscillating A ε) (rateHigherMeanFlux A χ Φ ψ u₀) v₂ →
      let w := fun x => u x - u₀ x - ε • firstOrderTerm χ ε u₀ x -
        ε ^ 2 • rateSecondOrderTerm ψ ε u₀ x
      ∃ v₃ v₄,
        RateNaturalNeumann Ω (oscillating A ε) (ε • rateHigherOscFlux A χ Φ ψ ε u₀) v₃ ∧
        RateNaturalNeumann Ω (oscillating A ε) (-(ε ^ 2 • rateHigherLastFlux A ψ ε u₀)) v₄ ∧
        EqOn (fun x => w x - volumeMean Ω.interior w)
          (ε • v₁ + ε • v₂ + v₃ + v₄) (closure Ω.interior)

/-- PROOF §8.2, used in §8.3. The removed periodic terms have small volume
mean, and the second-order term has small L² norm after multiplication by ε².
Constants depend only on the domain and the periodic cells. -/
def RateHigherMean.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (ψ : SecondCorrector d m),
    3 ≤ d → IsCorrector A χ → HasSecondCorrectors A H χ ψ → ∃ C > 0,
    ∀ (u : Field d m) (ε : ℝ), SmoothNear (closure Ω.interior) u →
      ε ∈ Ioc 0 1 →
      let z := ε • firstOrderTerm χ ε u + ε ^ 2 • rateSecondOrderTerm ψ ε u
      Integrable z (bulk Ω) ∧
      ‖volumeMean Ω.interior z‖ ≤ C * ε ^ 2 * smoothWInfty Ω 2 u ∧
      LpBound 2 (bulk Ω) (ε ^ 2 • rateSecondOrderTerm ψ ε u)
        (C * ε ^ 2 * smoothWInfty Ω 2 u)

/-- PROOF §8.1(3), used in §8.3. The centered flux gives an extra half-power after
cutting off an ε-strip and integrating the skew potential by parts.
The constant uses the domain, ellipticity and the cells and potentials. -/
def RateHigherOscFluxError.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell : ℝ)
    (χ : Corrector d m) (Φ : FluxPotential d m) (ψ : SecondCorrector d m)
    (Ψ : Fin d → FluxPotential d m),
    3 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ → HasSecondCorrectors A H χ ψ → HasThirdPotential A χ Φ ψ Ψ →
    ∃ C > 0, ∀ (u v : Field d m) (ε : ℝ),
      SmoothNear (closure Ω.interior) u → ε ∈ Ioc 0 1 →
      RateNaturalNeumann Ω (oscillating A ε) (ε • rateHigherOscFlux A χ Φ ψ ε u) v →
      LpBound 2 (bulk Ω) v (C * ε ^ (3 / 2 : ℝ) * smoothWInfty Ω 3 u)

/-- PROOF §8.1(4), used in §8.3. Energy bounds the last flux without a cutoff.
The constant depends on the domain, ellipticity, the coefficients and second cells. -/
def RateHigherLastFluxError.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell : ℝ)
    (χ : Corrector d m) (ψ : SecondCorrector d m),
    3 ≤ d → Elliptic ell A → SmoothCoefficients A → HasSecondCorrectors A H χ ψ →
    ∃ C > 0, ∀ (u v : Field d m) (ε : ℝ),
      SmoothNear (closure Ω.interior) u → ε ∈ Ioc 0 1 →
      RateNaturalNeumann Ω (oscillating A ε) (-(ε ^ 2 • rateHigherLastFlux A ψ ε u)) v →
      LpBound 2 (bulk Ω) v (C * ε ^ 2 * smoothWInfty Ω 3 u)

end BoundaryLayers
