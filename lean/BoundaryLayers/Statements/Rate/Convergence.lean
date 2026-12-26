/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Rate.Boundary

/-! Collar estimates, localized duality, and the quantitative rates. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§6.2 and 6.4. The weak effective solution pairs with the constant
adjoint's volume-centered source by its prescribed boundary functional.
The original test force appears on the left because the solution has zero mean. -/
def RateWeakLimitPairing.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (H : Tensor d m) (F φ q u : Field d m)
    (gbar : Point d → Vec (NeumannIndex d m)),
    2 ≤ d → SmoothNear (closure Ω.interior) F →
    MemLp q ⊤ (surface Ω) → MemLp gbar ⊤ (surface Ω) →
    WeakNeumann Ω H 0 (neumannBoundary Ω q gbar) u →
    BdryTestSolution Ω .conormal (adjoint (fun _ => H))
      (rateAdjointSource Ω .conormal F) φ →
    Integrable (fun x => inner ℝ (u x) (F x)) (bulk Ω) ∧
    Integrable (rateLimitN Ω gbar φ) (surface Ω) ∧
    Integrable (fun x => inner ℝ (q x) (φ x)) (surface Ω) ∧
    (∫ x, inner ℝ (u x) (F x) ∂bulk Ω) =
      (∫ x, inner ℝ (q x) (φ x) ∂surface Ω) - ∫ x, rateLimitN Ω gbar φ x ∂surface Ω

/-- PROOF §6.4, used in both L² rates. The logarithmic bound also includes
the bounded Dirichlet case. The size constant and the loss are fixed first. -/
def RateCollarError.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (V δ σ : ℝ),
    2 ≤ d → 0 < V → 0 < δ → δ < 1 / 4 → 4 * δ ≤ σ →
    ∃ C > 0, ∀ (Ωbad : Set (Point d)) (ε B : ℝ) (u : Field d m),
      MeasurableSet Ωbad → Ωbad ⊆ Ω.interior → ε ∈ Ioc 0 1 → 0 ≤ B →
      let h := ε ^ (1 - δ)
      volume Ωbad ≤ ENNReal.ofReal (V * h * (1 + |Real.log h|)) →
      AEStronglyMeasurable u (bulk Ω) →
      (∀ᵐ x ∂bulk Ω, ‖u x‖ ≤ B * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹))) →
      LpBound 2 (volume.restrict Ωbad) u (C * ε ^ (lowDimensionalBase d - σ) * B)

/-- PROOF §6.4, used in the Dirichlet and Neumann rates. A dual bound against
compact tests off closed padded balls controls the L² norm off the open balls.
No mean restriction is placed on the compact tests. -/
def RateOffCollarDual.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (S : Finset (Point d)) (a : Point d → ℝ)
    (p : Point d → Point d) (u : Field d m) (B : ℝ),
    2 ≤ d → (∀ x ∈ S, 0 < a x) → 0 ≤ B → MemLp u 2 (bulk Ω) →
    (∀ F : Field d m, ContDiff ℝ ∞ F → HasCompactSupport F →
      tsupport F ⊆ rateTestRegion Ω S a p →
      Integrable (fun x => inner ℝ (u x) (F x)) (bulk Ω) ∧
      |(∫ x, inner ℝ (u x) (F x) ∂bulk Ω)| ≤ B * normLp 2 (bulk Ω) F) →
    LpBound 2 (volume.restrict (Ω.interior \ dioCollar Ω S a p)) u B

/-- PROOF §§6.4 and 8.1. The Dirichlet L² rate with a linear input factor.
The constant and fast derivative order depend on the loss, fixed geometry and
coefficients and their cells. They are fixed before the input and the scale. -/
def RateDirichletL2.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (ell : ℝ) (χ χstar : Corrector d m),
    2 ≤ d → 0 < m → Elliptic ell A → SmoothCoefficients A → HasCells A χ χstar H →
    ∀ σ > 0, ∃ k : ℕ, ∃ C > 0,
      ∀ (g : BoundaryInput d (Fin m)) (B : ℝ) (gbar : Field d m),
        SmoothDatum g → RateDatumBound Ω k g B → DirichletData Ω A H χstar g gbar →
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u u₀,
          ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u →
          BoundedDirichlet Ω H gbar u₀ →
          LpBound 2 (bulk Ω) (u - u₀) (C * ε ^ (lowDimensionalBase d - σ) * B)

/-- PROOF §§6.2, 6.4 and 8.1. Centered Neumann L² rate with a linear input factor.
The constant and fast derivative order use the same dependencies as in Dirichlet. -/
def RateNeumannL2.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (ell : ℝ) (χ χstar : Corrector d m),
    2 ≤ d → 0 < m → Elliptic ell A → SmoothCoefficients A → HasCells A χ χstar H →
    ∀ σ > 0, ∃ k : ℕ, ∃ C > 0,
      ∀ (g₀ : BoundaryInput d (Fin m)) (g : BoundaryInput d (NeumannIndex d m))
        (B₀ B : ℝ) gbar,
        SmoothDatum g₀ → SmoothDatum g → RateDatumBound Ω k g₀ B₀ →
        RateDatumBound Ω k g B → NeumannData Ω A H χstar g gbar →
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u u₀,
          ClassicalNeumann Ω (oscillating A ε) 0
            (oscillatingFlux Ω g (centeredOscillatingLoad Ω g₀ ε) ε) u →
          WeakNeumann Ω H 0 (neumannBoundary Ω (centeredAverageLoad Ω g₀) gbar) u₀ →
          LpBound 2 (bulk Ω) (u - u₀) (C * ε ^ (lowDimensionalBase d - σ) * (B₀ + B))

/-- PROOF §6.4, used in AKMP and Combined. Finite-exponent Dirichlet rate from
the L² rate and uniform L∞ bounds. Constants may depend on the inputs, q, and loss. -/
def RateDirichletPower.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (g : BoundaryInput d (Fin m)) (gbar : Field d m),
    (∃ B > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u u₀,
      ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u →
      BoundedDirichlet Ω H gbar u₀ →
      MemLp (u - u₀) ⊤ (bulk Ω) ∧ lpNorm (u - u₀) ⊤ (bulk Ω) ≤ B) →
    (∀ σ > 0, ∃ C > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u u₀,
      ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u →
      BoundedDirichlet Ω H gbar u₀ →
      LpBound 2 (bulk Ω) (u - u₀) (C * ε ^ (lowDimensionalBase d - σ))) →
    DirichletRate Ω A H g gbar (optimalBase d)

end BoundaryLayers
