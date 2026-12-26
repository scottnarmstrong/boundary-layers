/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Solve

/-! First cell columns and the constant homogenized tensor. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §2 and §7. The affine cell equation reduces to a forcing in divergence form.
The affine input flux is smooth and periodic. -/
def CellAffineReduction.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m), SmoothCoefficients A → ∀ k β,
    (∀ i, TorusSmooth (flux A (affine k β) i)) ∧
    ∀ u : Field d m, TorusSmooth u → ∀ x,
      ellipticOp A (fun y => affine k β y + u y) x =
        ellipticOp A u x - cellDiv (flux A (affine k β)) x

/-- PROOF §2 and §7. Swapping both pairs of indices preserves the ellipticity
parameter, smooth periodicity and bounds on coefficient derivatives. -/
def CellAdjointCoefficients.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m),
    (Elliptic ell A → Elliptic ell (adjoint A)) ∧
    (SmoothCoefficients A → SmoothCoefficients (adjoint A)) ∧
    ∀ k M, CoefficientBound k M A → CoefficientBound k M (adjoint A)

/-- SZ16 L486–507, PROOF §2 and §7. The normalized first cell correctors exist uniquely,
including for the adjoint upon applying the same fact to that tensor. -/
def CellCorrectors.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m),
    Elliptic ell A → SmoothCoefficients A → ∃! χ : Corrector d m, IsCorrector A χ

/-- PROOF §2, §4 and §7. Derivative bounds for every first cell column.
The constant depends only on `d,m,k,ell,M`, and applies to the adjoint as well. -/
def CellCorrectorBounds.Stmt : Prop :=
  ∀ (d m k : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound (k + d + 2) M A →
      IsCorrector A χ → ∀ j β, CellJetBound k C (χ j β)

/-- PROOF §2 and §7. Testing paired adjoint columns gives the double transpose identity. -/
def CellAdjointEffective.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m) (χ χstar : Corrector d m),
    SmoothCoefficients A → IsCorrector A χ → IsCorrector (adjoint A) χstar →
    (fun _ : Point d => effective (adjoint A) χstar) = adjoint (fun _ => effective A χ)

/-- PROOF §2 and §7. The lower ellipticity constant is preserved. A full coefficient bound
controls the upper constant, which depends only on `d,m,ell,M`. -/
def CellHomogenizedEnergy.Stmt : Prop :=
  ∀ (d m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ K > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A →
      CoefficientBound 0 M A → IsCorrector A χ →
      ∀ (y : Point d) (ξ : Fin d → Fin m → ℝ),
        ell * gradientNormSq ξ ≤ energyForm (fun _ => effective A χ) y ξ ∧
        energyForm (fun _ => effective A χ) y ξ ≤ K * gradientNormSq ξ

/-- PROOF §7. Coercivity makes the normal system block invertible, uniformly over unit normals.
The inverse has Euclidean operator norm at most `ell⁻¹`. -/
def CellNormalInverse.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (H : Tensor d m), 0 < ell →
    (∀ y ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) y ξ) →
    ∀ (n : Point d), ‖n‖ = 1 →
      IsUnit (normalBlock H n).det ∧
      ∀ b : Value m,
        ‖vec (((normalBlock H n)⁻¹).mulVec fun i => b i)‖ ≤ ell⁻¹ * ‖b‖

/-- PROOF §2, §7 and in the proofs of the main theorems. The cells and both effective tensors
satisfy `HasCells`, and the homogenized lower bound still holds with `ell`. -/
def CellHasCells.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m), Elliptic ell A → SmoothCoefficients A →
    ∃ (χ χstar : Corrector d m) (H : Tensor d m), HasCells A χ χstar H ∧
      ∀ y ξ, ell * gradientNormSq ξ ≤ energyForm (fun _ => H) y ξ

end BoundaryLayers
