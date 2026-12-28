/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
public import BoundaryLayers.Defs.Phase.Spectrum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Abstract lemmas for the regularity of the homogenized data. In all of them `K ≥ 2` is one large number, and
"polynomial" bounds are powers of `K` with exponents which do not depend on `K` or on the spaces. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

/-- A dissipative evolution of pairs has two invariant graphs over the first coordinate, of the solutions which decay
at `+∞` and at `-∞`. The graph maps, their inverses, the inverse of their difference and the decay rates are bounded by
powers of `K`, uniformly in the dimension. -/
def RegGraphSplit.Stmt : Prop :=
  ∃ c : ℕ, ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (K : ℝ) (M : U × U →L[ℂ] U × U), 2 ≤ K → GraphDissipative K⁻¹ K M →
    ∃ X X' Y Y' Z : U →L[ℂ] U,
      GraphInvariant M X ∧ GraphInvariant M Y ∧
      (∀ u, X' (X u) = u ∧ X (X' u) = u ∧ Y' (Y u) = u ∧ Y (Y' u) = u ∧
        Z (X u - Y u) = u ∧ X (Z u) - Y (Z u) = u) ∧
      ‖X‖ ≤ K ^ c ∧ ‖X'‖ ≤ K ^ c ∧ ‖Y‖ ≤ K ^ c ∧ ‖Y'‖ ≤ K ^ c ∧ ‖Z‖ ≤ K ^ c ∧
      (∀ u, (K ^ c)⁻¹ * ‖u‖ ^ 2 ≤ (inner ℂ u (X u)).re ∧ (inner ℂ u (Y u)).re ≤ -((K ^ c)⁻¹ * ‖u‖ ^ 2)) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp ((t : ℂ) • graphGenerator M X)‖ ≤ K ^ c * Real.exp (-(t / K ^ c)) ∧
        ‖NormedSpace.exp ((-t : ℂ) • graphGenerator M Y)‖ ≤ K ^ c * Real.exp (-(t / K ^ c))

/-- A solution of the evolution which tends to zero at `+∞` stays on the forward graph. -/
def RegGraphUnique.Stmt : Prop :=
  ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (K : ℝ) (M : U × U →L[ℂ] U × U) (X : U →L[ℂ] U), 2 ≤ K → GraphDissipative K⁻¹ K M →
    GraphInvariant M X → (∀ u, 0 ≤ (inner ℂ u (X u)).re) →
    ∀ z : ℝ → U × U, ContinuousOn z (Ici 0) → (∀ t > 0, HasDerivAt z (M (z t)) t) →
      Filter.Tendsto z Filter.atTop (nhds 0) → ∀ t ≥ 0, (z t).2 = X (z t).1

/-- Quantitative continuation of a solution of an equation which is at most quadratic in the unknown. -/
def RegContinuation.Stmt : Prop :=
  ∀ e : ℕ → ℕ, ∃ (b : ℕ) (e' : ℕ → ℕ),
    ∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      (K : ℝ) (x₀ : E) (p : E → G) (q : E → F →L[ℝ] G) (r : E → F →L[ℝ] F →L[ℝ] G) (y₀ : F) (J : G →L[ℝ] F),
      2 ≤ K →
      PowerBound (Metric.ball x₀ (K ^ e 0)⁻¹) K e p → PowerBound (Metric.ball x₀ (K ^ e 0)⁻¹) K e q →
      PowerBound (Metric.ball x₀ (K ^ e 0)⁻¹) K e r → ‖y₀‖ ≤ K ^ e 0 → ‖J‖ ≤ K ^ e 0 →
      p x₀ + q x₀ y₀ + r x₀ y₀ y₀ = 0 →
      (∀ g, q x₀ (J g) + r x₀ (J g) y₀ + r x₀ y₀ (J g) = g) →
      (∀ y, J (q x₀ y + r x₀ y y₀ + r x₀ y₀ y) = y) →
      ∃ y : E → F, y x₀ = y₀ ∧ PowerBound (Metric.ball x₀ (K ^ b)⁻¹) K e' y ∧
        ∀ x ∈ Metric.ball x₀ (K ^ b)⁻¹, p x + q x (y x) + r x (y x) (y x) = 0

/-- Interpolation: polynomial bounds for all derivatives and a very small sup norm give small derivatives. The point
need not be the center of a ball; it is enough that a convex neighborhood contains a ball of polynomial size. -/
def RegInterpolation.Stmt : Prop :=
  ∀ (e : ℕ → ℕ) (b D j N : ℕ), ∃ N' : ℕ,
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F],
      Module.finrank ℝ E ≤ D →
      ∀ (K : ℝ) (S : Set E) (y : E) (f : E → F), 2 ≤ K → IsOpen S → Convex ℝ S →
        Metric.ball y (K ^ b)⁻¹ ⊆ S → Bornology.IsBounded S → Metric.diam S ≤ K →
        PowerBound S K e f → (∀ x ∈ S, ‖f x‖ ≤ (K ^ N')⁻¹) →
        ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ (K ^ N)⁻¹

/-- Two rational directions are separated by the inverse product of their heights, and a frequency which is not
parallel to a rational direction has a tangential part of size at least the inverse height. -/
def RegLatticeSeparation.Stmt : Prop :=
  ∀ (d : ℕ) (j k : Fin d → ℤ), j ≠ 0 → k ≠ 0 →
    let ν := ‖lattice j‖⁻¹ • lattice j
    let μ := ‖lattice k‖⁻¹ • lattice k
    (ν = μ ∨ (‖lattice j‖ * ‖lattice k‖)⁻¹ ≤ ‖ν - μ‖) ∧
    (project ν (lattice k) = 0 ∨ ‖lattice j‖⁻¹ ≤ ‖project ν (lattice k)‖) ∧
    (project ν (lattice k) = 0 → μ = ν ∨ μ = -ν)

/-- One cone: derivatives of order `j` grow at most like `|x - a| ^ (1 - j)`, and the function is Lipschitz. -/
def RegConeDerivatives.Stmt : Prop :=
  ∀ D j : ℕ, 1 ≤ D → ∃ C > 0, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : EuclideanSpace ℝ (Fin D)) (b : ℕ → ℝ) (B : ℝ × EuclideanSpace ℝ (Fin D) → V), ConeProfile b B →
    ContDiffOn ℝ ∞ (cone a B) {a}ᶜ ∧
    (∀ x, x ≠ a → ‖iteratedFDeriv ℝ j (cone a B) x‖ ≤
      C * (∑ i ∈ Finset.range (j + 1), b i) * ‖x - a‖ ^ (1 - (j : ℤ))) ∧
    ∀ x y, ‖cone a B x - cone a B y‖ ≤ C * (b 0 + b 1) * ‖x - y‖

/-- One cone: through order `D` the derivatives off the center are integrable and are the weak derivatives. -/
def RegConeWeak.Stmt : Prop :=
  ∀ D j : ℕ, 1 ≤ D → j + 1 ≤ D → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (a : EuclideanSpace ℝ (Fin D)) (b : ℕ → ℝ) (B : ℝ × EuclideanSpace ℝ (Fin D) → V), ConeProfile b B →
    Integrable (iteratedFDeriv ℝ (j + 1) (cone a B)) volume ∧
    ∀ (φ : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x v • iteratedFDeriv ℝ j (cone a B) x =
        -∫ x, φ x • fderiv ℝ (iteratedFDeriv ℝ j (cone a B)) x v

end BoundaryLayers
