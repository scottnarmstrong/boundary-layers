/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Rate.Boundary
public import BoundaryLayers.Defs.Rate.Higher

/-! Compatibility and estimates for the homogenized boundary layer. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §§8.1 and 8.3. Extend the slow field smoothly for the separated datum.
It agrees on a neighborhood of the closed domain. The primitive bound uses only
the first two interior derivatives; its constant uses the flux potential and order. -/
def RateHigherPrimitiveData.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (Φ : FluxPotential d m),
    3 ≤ d → HasFluxPotential A H χ Φ →
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ u : Field d m, SmoothNear (closure Ω.interior) u →
      ∃ v, ContDiff ℝ ∞ v ∧ (∃ U, IsOpen U ∧ closure Ω.interior ⊆ U ∧ EqOn v u U) ∧
        SmoothDatum (rateHigherPrimitive Φ v) ∧
        ∀ k, RateDatumBound Ω k (rateHigherPrimitive Φ v) (C k * smoothWInfty Ω 2 u)

/-- PROOF §8.1(2), used in §8.3. The fixed natural mean flux and its volume
divergence have compatible integrals. Its two solutions can be compared at
order ε¹ᐟ². The constant uses geometry, ellipticity and the cell tensors. -/
def RateHigherFixedFlux.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (ell : ℝ) (χ χstar : Corrector d m) (Φ : FluxPotential d m) (ψ : SecondCorrector d m),
    3 ≤ d → Elliptic ell A → SmoothCoefficients A → HasCells A χ χstar H →
    HasFluxPotential A H χ Φ → HasSecondCorrectors A H χ ψ →
    ∃ C > 0, ∀ u : Field d m, SmoothNear (closure Ω.interior) u →
      let G := rateHigherMeanFlux A χ Φ ψ u
      SmoothNear (closure Ω.interior) G ∧
      EqOn (-fluxDiv G) (higherSource (thirdOrderCoefficient A χ Φ ψ) u) Ω.interior ∧
      ∃ v, RateNaturalNeumann Ω (fun _ => H) G v ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ vε, RateNaturalNeumann Ω (oscillating A ε) G vε ∧
          LpBound 2 (bulk Ω) (vε - v) (C * Real.sqrt ε * smoothWInfty Ω 3 u)

/-- PROOF §8.3, used in the higher rate. The sum of the two effective components
has the required bulk source and the flux (g_*). The bound is linear in the
surface gradient and the slow field's first two derivatives. -/
def RateHigherLimit.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (Φ : FluxPotential d m) (ψ : SecondCorrector d m),
    3 ≤ d →
    (∀ k l β, ∀ y ∈ cell d, DifferentiableAt ℝ (ψ k l β) y) →
    (∀ k i l α β, Integrable (thirdOrderIntegrand A χ Φ ψ k i l α β) (torus d)) →
    ∃ C : ℝ → ℝ, (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1), 0 < C q) ∧
    ∀ (u v₁ v₂ : Field d m) (gbar : Point d → Vec (NeumannIndex d m))
      (D : Point d → Vec (NeumannIndex d m × Fin d)),
      SmoothNear (closure Ω.interior) u → TangentialGradient Ω gbar D →
      WeakNeumann Ω H 0 (neumannBoundary Ω 0 gbar) v₁ →
      let G := rateHigherMeanFlux A χ Φ ψ u
      RateNaturalNeumann Ω (fun _ => H) G v₂ →
      let gstar := rateHigherGstar Ω G D
      Integrable gstar (surface Ω) ∧
      (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1), MemLp D (exponent q) (surface Ω) →
        LpBound q (surface Ω) gstar
          (C q * (normLp q (surface Ω) D + smoothWInfty Ω 2 u))) ∧
      WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u)
        (fluxPairing Ω gstar) (v₁ + v₂)

/-- PROOF §§8.1–8.3, used in SZ16 Theorem 9.1. The microscopic and homogenized
components use the cells and skew potentials chosen before the input.
Both families of constants depend on those cells, the coefficients, the domain,
ellipticity and the displayed exponent. -/
def RateHigherExpansion.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (ell : ℝ)
    (χ χstar : Corrector d m) (Φ : FluxPotential d m) (ψ : SecondCorrector d m)
    (Ψ : Fin d → FluxPotential d m),
    3 ≤ d → 0 < m → Elliptic ell A → SmoothCoefficients A → HasCells A χ χstar H →
    HasFluxPotential A H χ Φ → HasSecondCorrectors A H χ ψ →
    HasThirdPotential A χ Φ ψ Ψ →
    ∃ C K : ℝ → ℝ, (∀ σ ∈ Ioo (0 : ℝ) (1 / 2), 0 < C σ) ∧
      (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1), 0 < K q) ∧
      ∀ F g u₀ : Field d m, ClassicalNeumann Ω (fun _ => H) F g u₀ →
        ∃ gstar vbl,
          (∀ q ∈ Ioo (1 : ℝ) ((d : ℝ) - 1),
            LpBound q (surface Ω) gstar (K q * smoothWInfty Ω 2 u₀)) ∧
          Integrable gstar (surface Ω) ∧
          WeakNeumann Ω H (higherSource (thirdOrderCoefficient A χ Φ ψ) u₀)
            (fluxPairing Ω gstar) vbl ∧ HigherRate Ω A χ C F g u₀ vbl

end BoundaryLayers
