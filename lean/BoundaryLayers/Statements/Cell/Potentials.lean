/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Potentials
public import BoundaryLayers.Defs.Cell.Solve

/-! Periodic Poisson and skew-potential problems. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §4 and §8. Normalized Poisson solvability with the positive Laplacian.
`C k` depends on `d,m,k`. The solution works for every finite-order bound. -/
def TorusPoisson.Stmt : Prop :=
  ∀ (d m : ℕ), ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ g : Field d m, CellUnknown g →
      ∃ u : Field d m, CellUnknown u ∧ cellLaplacian u = g ∧
        (∀ v : Field d m, CellUnknown v → cellLaplacian v = g → v = u) ∧
        ∀ k B, CellJetBound (k + d + 2) B g → CellJetBound k (C k * B) u

/-- PROOF §8.2. A mean-zero periodic function is a divergence.
The bounds for all orders use one potential, with constants depending on `d,m,k`. -/
def TorusMeanZeroDivergence.Stmt : Prop :=
  ∀ (d m : ℕ), ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ g : Field d m, CellUnknown g →
      ∃ Z : Fin d → Field d m, (∀ i, CellUnknown (Z i)) ∧ cellDiv Z = g ∧
        ∀ k B, CellJetBound (k + d + 3) B g → ∀ i, CellJetBound k (C k * B) (Z i)

/-- SLN L1956–2002, PROOF §2, §4 and §8. A divergence-free mean-zero row has
a skew potential. The constants depend only on `d,m,k`. -/
def TorusSkewPotential.Stmt : Prop :=
  ∀ (d m : ℕ), ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ b : Fin d → Field d m, (∀ i, CellUnknown (b i)) → cellDiv b = 0 →
      ∃ Φ : Fin d → Fin d → Field d m,
        (∀ j i, CellUnknown (Φ j i) ∧ Φ j i = -(Φ i j)) ∧
        (∀ i, cellDiv (fun j => Φ j i) = b i) ∧
        ∀ k B, (∀ i, CellJetBound (k + d + 3) B (b i)) →
          ∀ j i, CellJetBound k (C k * B) (Φ j i)

/-- SZ16 L3510–3524, PROOF §2, §4 and §8. The literal first-order flux defect is
a smooth normalized solenoidal row. Apply to the adjoint with its own effective tensor. -/
def CellFluxDefect.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m) (χ : Corrector d m), SmoothCoefficients A →
    IsCorrector A χ → ∀ k β,
      (∀ i, CellUnknown (fluxDefect A (effective A χ) χ i k β)) ∧
      cellDiv (fun i => fluxDefect A (effective A χ) χ i k β) = 0

/-- PROOF §2, §4 and §8. Bounds on the periodic flux-defect columns.
The constant depends only on `d,m,k,ell,M`. -/
def CellFluxDefectBounds.Stmt : Prop :=
  ∀ (d m k : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound (k + d + 3) M A →
      IsCorrector A χ → ∀ i j β, CellJetBound k C (fluxDefect A (effective A χ) χ i j β)

/-- SZ16 L736–753 and L3510–3524, PROOF §2, §4 and §8. The first-order cell flux
has a skew potential. Bounds for the chosen potential depend only on `d,m,k` and the
stated flux defect bounds. Apply to the adjoint with its own effective tensor. -/
def CellFluxPotential.Stmt : Prop :=
  ∀ (d m : ℕ), ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ (A : Coeff d m) (χ : Corrector d m), SmoothCoefficients A → IsCorrector A χ →
      let H := effective A χ
      ∃ Φ : FluxPotential d m, HasFluxPotential A H χ Φ ∧
        ∀ r B, (∀ i k β, CellJetBound (r + d + 3) B (fluxDefect A H χ i k β)) →
          ∀ j i k β, CellJetBound r (C r * B) (Φ j i k β)

/-- SZ16 L3525–3535, PROOF §8. The normalized second cell columns exist uniquely. -/
def CellSecondCorrectors.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m) (χ : Corrector d m),
    Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    ∃! u₂ : SecondCorrector d m, HasSecondCorrectors A (effective A χ) χ u₂

/-- SZ16 L3557–3573, PROOF §8. The third-order flux is smooth, periodic and divergence
free in its flux index. Its average is exactly the shared third-order coefficient. -/
def CellThirdFlux.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) (u₂ : SecondCorrector d m),
    SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A (effective A χ) χ Φ →
    HasSecondCorrectors A (effective A χ) χ u₂ →
    ∀ k l β, (∀ i, TorusSmooth (thirdOrderFlux A χ Φ u₂ k i l β) ∧
      Integrable (thirdOrderFlux A χ Φ u₂ k i l β) (torus d) ∧
      average (thirdOrderFlux A χ Φ u₂ k i l β) =
        vec (fun α => thirdOrderCoefficient A χ Φ u₂ k i l α β)) ∧
      cellDiv (fun i => thirdOrderFlux A χ Φ u₂ k i l β) = 0

/-- SZ16 L3574–3579, PROOF §8. The centered third-order flux is the divergence
of a skew potential in the divergence and flux slots. Its bounds follow by applying
`TorusSkewPotential` to each fixed column. -/
def CellThirdPotential.Stmt : Prop :=
  ∀ (d m : ℕ), ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ (A : Coeff d m) (χ : Corrector d m)
      (Φ : FluxPotential d m) (u₂ : SecondCorrector d m),
      SmoothCoefficients A → IsCorrector A χ →
      HasFluxPotential A (effective A χ) χ Φ →
      HasSecondCorrectors A (effective A χ) χ u₂ →
      ∃ Ψ : Fin d → FluxPotential d m,
        HasThirdPotential A χ Φ u₂ Ψ ∧
        ∀ r B, (∀ i k l β,
          CellJetBound (r + d + 3) B (thirdOrderFlux A χ Φ u₂ k i l β)) →
          ∀ j i k l β, CellJetBound r (C r * B) (Ψ j i k l β)

/-- PROOF §8. Bounds for any normalized second cell columns. The bound depends only
on `d,m,k,ell,M`, with `M` bounding finitely many coefficients and derivatives. -/
def CellSecondCorrectorBounds.Stmt : Prop :=
  ∀ (d m k : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m) (u₂ : SecondCorrector d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound (k + 2 * d + 5) M A →
      IsCorrector A χ → HasSecondCorrectors A (effective A χ) χ u₂ →
      ∀ i j β, CellJetBound k C (u₂ i j β)

/-- PROOF §8. The second columns and both skew potentials can be fixed before the
derivative order. With coefficient bound `M` the jet estimates depend only on
`d,m,ell,k,M`. -/
def CellHigherOrderBounds.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ), 0 < ell → ∃ C : ℕ → ℝ → ℝ, (∀ k M, 0 < C k M) ∧
    ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
      ∃ (Φ : FluxPotential d m) (u₂ : SecondCorrector d m) (Ψ : Fin d → FluxPotential d m),
        HasFluxPotential A (effective A χ) χ Φ ∧
        HasSecondCorrectors A (effective A χ) χ u₂ ∧ HasThirdPotential A χ Φ u₂ Ψ ∧
        ∀ k M, 0 ≤ M → CoefficientBound (k + 3 * d + 9) M A →
          (∀ j i l β, CellJetBound k (C k M) (Φ j i l β)) ∧
          (∀ i l β, CellJetBound k (C k M) (u₂ i l β)) ∧
          (∀ j i k' l β, CellJetBound k (C k M) (Ψ j i k' l β))

end BoundaryLayers
