/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Data.Surface
public import BoundaryLayers.Defs.Main.Convergence

/-! Regularity of the homogenized data. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BoundaryLayers

/-- PROOF §§7.6 and 8.3, SZ17 L279–299. One order k depending on d and p suffices
for both data and every system size. The constant in each estimate has exactly
the dependencies of SZ17SobolevEstimate. Includes the endpoint p = 1 for SZ16. -/
def DataQuantitativeSobolev.Stmt : Prop :=
  ∀ (d : ℕ) (p : ℝ), 2 ≤ d → 1 ≤ p → ∃ k : ℕ, 1 < k ∧
    ∀ m : ℕ, 0 < m →
      SZ17SobolevEstimate (Fin m) d m DirichletData p k ∧
      SZ17SobolevEstimate (NeumannIndex d m) d m NeumannData p k

/-- PROOF §§6.4 and 7.6. The constants depend on the fixed coefficients, domain,
dimension and Hölder exponent, with input dependence linear in rmsC1. The
same representative works for all orders and equals the formula at good points. -/
def DataQuantitativeHolder.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 0 < m → ∀ (Ω : Domain d) (ℓ : ℝ) (A : Coeff d m)
    (χ χstar : Corrector d m) (H : Tensor d m),
    Elliptic ℓ A → SmoothCoefficients A → HasCells A χ χstar H →
    ∃ C : ℝ → ℝ, (∀ α, 0 < α → α < 1 → 0 < C α) ∧
    (∀ g u, SmoothDatum g → DirichletData Ω A H χstar g u →
      ∃ v, v =ᵐ[surface Ω] u ∧
        (∀ x ∈ boundary Ω, v x = u x) ∧
        ∀ α, 0 < α → α < 1 → DataHolderBound Ω α v (C α * rmsC1 Ω g)) ∧
    (∀ g u, SmoothDatum g → NeumannData Ω A H χstar g u →
      ∃ v, v =ᵐ[surface Ω] u ∧
        (∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → v x = u x) ∧
        ∀ α, 0 < α → α < 1 → DataHolderBound Ω α v (C α * rmsC1 Ω g))

/-- PROOF §§7.6 and 8.3, SZ16 L186–193 and L337–342. One order depending
on dimension works over both subcritical ranges. Constants retain their q dependence. -/
def DataSZ16Sobolev.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 0 < m →
    DirichletSobolevEstimate d m k ∧ DirichletFractionalEstimate d m k ∧
    NeumannSobolevEstimate d m k

end BoundaryLayers
