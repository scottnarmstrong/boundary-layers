/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Problems

/-! Second correctors and third-order effective coefficients. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ} {ι : Type*}

/-- The corrected microscopic cell flux minus its homogenized column. SZ16, (9.5). -/
def fluxDefect (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (i k : Fin d) (β : Fin m) (y : Point d) : Value m :=
  flux A (fun z => affine k β z + χ k β z) i y - vec fun α => H i k α β

/-- The array of flux-potential columns, with the first two indices reserved for the skew pair. SZ16, (9.6). -/
abbrev FluxPotential (d m : ℕ) := Fin d → Fin d → Corrector d m
/-- Second cell-corrector columns indexed by two spatial directions and an input component. SZ16, (9.7). -/
abbrev SecondCorrector (d m : ℕ) := Fin d → Corrector d m

/-- Smooth periodic zero-mean skew flux potentials whose divergence in the first index gives the flux defect. SZ16,
(9.6). -/
def HasFluxPotential (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) : Prop :=
  (∀ l i k β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (Φ l i k β) ∧ Periodic (Φ l i k β) ∧
    Integrable (Φ l i k β) (torus d) ∧ average (Φ l i k β) = 0 ∧
    Φ l i k β = -(Φ i l k β)) ∧
  ∀ i k β y, fluxDefect A H χ i k β y = ∑ l, derivCoord l (Φ l i k β) y

/-- The flux contribution A_iℓ χ_k from the slow derivative of the first corrector. SZ16, (9.7). -/
def secondFlux (A : Coeff d m) (χ : Corrector d m) (i k l : Fin d)
    (β : Fin m) (y : Point d) : Value m :=
  vec fun α => ∑ γ, A y i l α γ * χ k β y γ

/-- The second-order cell equations for smooth periodic zero-mean columns, with source given by the flux defect
plus the divergence of the first-corrector flux. SZ16, (9.7). -/
def HasSecondCorrectors (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (ψ : SecondCorrector d m) : Prop :=
  ∀ k l β, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (ψ k l β) ∧ Periodic (ψ k l β) ∧
    Integrable (ψ k l β) (torus d) ∧ average (ψ k l β) = 0 ∧
    ∀ y, ellipticOp A (ψ k l β) y =
      fluxDefect A H χ k l β y + ∑ i, derivCoord i (secondFlux A χ i k l β) y

/-- The microscopic third-order coefficient: flux potential minus first- and second-corrector flux terms in the
indicated index order. SZ16, (9.10). -/
def thirdOrderIntegrand (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (ψ : SecondCorrector d m) (k i l : Fin d) (α β : Fin m) (y : Point d) : ℝ :=
  Φ k i l β y α - secondFlux A χ i k l β y α - flux A (ψ k l β) i y α

/-- The cell average defining the third-order tensor. SZ16, (9.10). -/
def thirdOrderCoefficient (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m)
    (ψ : SecondCorrector d m) (k i l : Fin d) : Block m :=
  Matrix.of fun α β => average (thirdOrderIntegrand A χ Φ ψ k i l α β)

/-- The negative contraction of the averaged third-order tensor with third derivatives of the leading solution.
SZ16, (9.3). -/
def higherSource (c : Fin d → Fin d → Fin d → Block m) (u : Field d m)
    (x : Point d) : Value m :=
  vec fun α => - ∑ k, ∑ i, ∑ l, ∑ β,
    c k i l α β * derivCoord k (derivCoord i (derivCoord l u)) x β

/-- The first-order oscillating corrector term χ(x/ε) applied to the gradient of u, before multiplication by ε.
SZ16, (9.2). -/
def firstOrderTerm (χ : Corrector d m) (ε : ℝ) (u : Field d m) (x : Point d) : Value m :=
  ∑ k, ∑ β, derivCoord k u x β • χ k β (ε⁻¹ • x)

/-- The sum of essential suprema on the interior of Fréchet derivatives of orders zero through k. SZ16, (9.2) and
(9.4). -/
def smoothWInfty (Ω : Domain d) (k : ℕ) (u : Field d m) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ r u) ⊤ (bulk Ω)

end BoundaryLayers
