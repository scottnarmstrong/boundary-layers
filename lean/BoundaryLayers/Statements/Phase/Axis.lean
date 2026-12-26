/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Spectrum

/-! Real-axis estimates for the abstract projected equations. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform

noncomputable section

namespace BoundaryLayers

/-- NOTE §5. For a unit normal all modal projections are orthogonal contractions.
Used by PhaseAxisBound and PhaseAxisDifference. -/
def PhaseAxisProjection.Stmt : Prop :=
  ∀ {d m : ℕ} (n : Point d), ‖n‖ = 1 →
    (∀ k ≠ 0, 0 < phaseP n k) →
    ∀ τ : ℝ, ∃ P : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m),
      (∀ x k, P x k = phaseProj n k τ (x k)) ∧
      ‖P‖ ≤ 1 ∧ (∀ x, P (P x) = P x) ∧
      ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)

/-- NOTE §5. Coercivity controls a vector from the two projected residuals.
The constant depends only on ell and M. Used by PhaseAxisBound and PhaseAxisDifference. -/
def PhaseProjectedBound.Stmt : Prop :=
  ∀ ell M : ℝ, 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A P : H →L[ℂ] H), PhaseAccretive ell M A →
    ‖P‖ ≤ 1 → (∀ x, P (P x) = P x) →
    (∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) →
    ∀ x, ‖x‖ ≤ C * (‖x - P x‖ + ‖P (A x)‖)

/-- NOTE §5. Uniform pointwise bound in the transform variable. The constant depends
only on ell,M. Used by PhaseGradientL1. -/
def PhaseAxisBound.Stmt : Prop :=
  ∀ ell M : ℝ, 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ {d m : ℕ} (n : Point d), ‖n‖ = 1 → (∀ k ≠ 0, 0 < phaseP n k) →
    ∀ (A : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      PhaseAccretive ell M A →
    ∀ (f q : PhaseSeq d (PhaseVec (Fin m))) (G : ℝ → PhaseSeq d (PhaseGrad d m)),
      PhaseAxisEq n A f q G →
      ∀ τ, ‖G τ‖ + ‖A (G τ)‖ ≤ C * (‖f‖ + ‖q‖)

/-- NOTE §5. A single modal projection and both sources have translation increments bounded by one
nonnegative scalar function. The multiplicative constant in its L² bound is independent of the
dimensions, the mode, the normal and the translation size. Used by PhaseAxisDifference. -/
def PhaseAxisIncrement.Stmt : Prop :=
  ∃ C > 0, ∀ {d : ℕ} (n : Point d), ‖n‖ = 1 →
    ∀ (k : PhaseMode d) (u : ℝ), 0 < u → (k ≠ 0 → 0 < phaseP n k) →
    ∃ D : ℝ → ℝ, (∀ τ, 0 ≤ D τ) ∧
      LpBound 2 volume D (C * phaseModulus (phaseP n k) u) ∧
      ∀ (m : ℕ) (τ : ℝ) (x : PhaseGrad d m) (f q : PhaseVec (Fin m)),
        ‖phaseProj n k (τ + u) x - phaseProj n k τ x‖ ≤ D τ * ‖x‖ ∧
        ‖phaseAxisF n k (τ + u) f - phaseAxisF n k τ f‖ ≤ D τ * ‖f‖ ∧
        ‖phaseAxisR n k (τ + u) q - phaseAxisR n k τ q‖ ≤ D τ * ‖q‖

/-- NOTE §5 with translation increments. Summable modal amplitudes control the L²
increment of the solution. The constant depends on ell,M. Used by PhaseAxisL1. -/
def PhaseAxisDifference.Stmt : Prop :=
  ∀ ell M : ℝ, 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ {d m : ℕ} (n : Point d), ‖n‖ = 1 → (∀ k ≠ 0, 0 < phaseP n k) →
    ∀ (A : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      PhaseAccretive ell M A →
    ∀ (f q : PhaseMode d → PhaseVec (Fin m)) (G : ℝ → PhaseSeq d (PhaseGrad d m))
      (c : PhaseMode d → ℝ),
      MemLp G 2 volume → PhaseAxisEq n A f q G → Summable c →
      (∀ τ k, ‖f k‖ + ‖q k‖ + ‖G τ k‖ + ‖A (G τ) k‖ ≤ c k) →
      ∀ u > 0, LpBound 2 volume (fun τ => G (τ + u) - G τ)
        (C * ∑' k, c k * phaseModulus (phaseP n k) u)

/-- NOTE §5, translation-increment summation. The geometric sum is uniform for p≥0.
Used by PhaseAxisL1. -/
def PhaseModulusSum.Stmt : Prop :=
  ∃ C > 0, ∀ p : ℝ, 0 ≤ p →
    HasSum (fun j : ℕ => Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹)
      (∑' j : ℕ, Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹) ∧
    (∑' j : ℕ, Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹) ≤ C

/-- NOTE §5. Abstract gradient L¹ estimate on the real depth line.
The constant depends only on ell,M. Both projected equations are imposed on the
classical Fourier transform of an L¹∩L² Hilbert-valued profile; preliminary L¹
membership in the layer application is qualitative at the fixed good normal.
Used by PhaseGradientL1. -/
def PhaseAxisL1.Stmt : Prop :=
  ∀ ell M : ℝ, 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ {d m : ℕ} (n : Point d), ‖n‖ = 1 → (∀ k ≠ 0, 0 < phaseP n k) →
    ∀ (A : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      PhaseAccretive ell M A →
    ∀ (f q : PhaseMode d → PhaseVec (Fin m))
      (E : ℝ → PhaseSeq d (PhaseGrad d m)) (c : PhaseMode d → ℝ),
      Integrable E → MemLp E 2 volume → PhaseAxisEq n A f q (𝓕 E) →
      Summable c →
      (∀ τ k, ‖f k‖ + ‖q k‖ + ‖(𝓕 E) τ k‖ + ‖A ((𝓕 E) τ) k‖ ≤ c k) →
      (∫ t, ‖E t‖) ≤ C * (normLp 2 volume E + ∑' k, c k)

end BoundaryLayers
