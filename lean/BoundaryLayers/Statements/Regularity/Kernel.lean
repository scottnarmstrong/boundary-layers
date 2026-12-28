/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Layers
public import BoundaryLayers.Defs.Regularity.Kernel
public import BoundaryLayers.Statements.Regularity.Outputs

/-! From the outputs of the layer problem to the kernels of the homogenized data, and to the data in local coordinates
of the boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- Fourier synthesis of a series of cones with rapidly decreasing coefficients, followed by a real linear map. -/
def RegSynthesis.Stmt : Prop :=
  ∀ (D : ℕ) (C : ℕ → ℕ → ℕ → ℝ), ∃ C' : ℕ → ℕ → ℝ, ∀ (F W : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ell : F →ₗ[ℝ] W) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (K₀ : Point (D + 1) → PhaseSeq (D + 1) F)
    (B : (Fin (D + 1) → ℤ) → ℝ × Point D → PhaseSeq (D + 1) F) (T : Point (D + 1) → PhaseSeq (D + 1) F),
    (∀ x, ‖ell x‖ ≤ ‖x‖) → IsFrame e → SphereSeries C e K₀ B T →
    ∃ K₁ B₁, KernelSeries C' e K₁ B₁ fun x y => ell (phaseSynthesis (T x) y)

/-- Sums, and products with smooth functions of the normal and the phase. -/
def RegKernelAlgebra.Stmt : Prop :=
  ∀ (D : ℕ) (C C' : ℕ → ℕ → ℝ) (c : ℕ → ℝ), ∃ C'' : ℕ → ℕ → ℝ, ∀ (W W' : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)), IsFrame e →
    (∀ K K' K₀ K₀' B B', KernelSeries (W := W) C e K₀ B K → KernelSeries C' e K₀' B' K' →
      ∃ K₁ B₁, KernelSeries C'' e K₁ B₁ fun x y => K x y + K' x y) ∧
    (∀ (a : Point (D + 1) × Point (D + 1) → W →L[ℝ] W') (K K₀ B), ContDiffOn ℝ ∞ a (shell (D + 1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D + 1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) → (∀ x, Periodic fun y => a (x, y)) →
      KernelSeries C e K₀ B K → ∃ K₁ B₁, KernelSeries C'' e K₁ B₁ fun x y => a (x, y) (K x y)) ∧
    ∀ a : Point (D + 1) × Point (D + 1) → W, ContDiffOn ℝ ∞ a (shell (D + 1) ×ˢ univ) →
      (∀ j, ∀ z ∈ shell (D + 1) ×ˢ univ, ‖iteratedFDeriv ℝ j a z‖ ≤ c j) → (∀ x, Periodic fun y => a (x, y)) →
      ∃ K₁ B₁, KernelSeries C'' e K₁ B₁ fun x y => a (x, y)

/-- The kernel of the homogenized Dirichlet datum. It depends on the coefficient only, and at every Diophantine normal
it is the multiplier in the definition of the datum. -/
def RegKernelDirichlet.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (M : ℕ → ℝ), 1 ≤ D → 0 < m → 0 < ell → ∃ C : ℕ → ℕ → ℝ,
    ∀ (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      SmoothCoefficients A → Elliptic ell A → (∀ r, CoefficientBound r (M r) A) → HasCells A χ χstar H → IsFrame e →
      ∃ K₀ B K, KernelSeries C e K₀ B K ∧ ∀ n V, Diophantine n → DirichletLayers A χstar n V →
        ∀ θ, K n θ = vec fun a : Fin m × Fin m => dirichletMultiplier A H χstar V n θ a.1 a.2

/-- The kernel of the homogenized Neumann array. -/
def RegKernelNeumann.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (M : ℕ → ℝ), 1 ≤ D → 0 < m → 0 < ell → ∃ C : ℕ → ℕ → ℝ,
    ∀ (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      SmoothCoefficients A → Elliptic ell A → (∀ r, CoefficientBound r (M r) A) → HasCells A χ χstar H → IsFrame e →
      ∃ K₀ B K, KernelSeries C e K₀ B K ∧ ∀ n V, NeumannLayers A H χstar n V →
        ∀ θ, K n θ = vec fun a : NeumannIndex (D + 1) m × NeumannIndex (D + 1) m =>
          ∑ β, neumannPrefactor H n a.1.1 a.1.2.2 β *
            fderiv ℝ (fun y => affine a.1.2.1 β y + χstar a.1.2.1 β y + V a.1.2.1 β (y, 0)) θ
              (tangent n a.2.1 a.2.2.1) a.2.2.2

/-- The kernel of the homogenized Dirichlet datum, with constants which depend only on finitely many derivatives of the
coefficient. The number of derivatives does not depend on the bounds. -/
def RegDirichletKernel.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → ∃ r : ℕ → ℕ → ℕ, ∀ ell : ℝ, 0 < ell → ∃ C : ℕ → ℕ → ℝ → ℝ,
    ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      SmoothCoefficients A → Elliptic ell A → (∀ i, CoefficientBound i (M i) A) → HasCells A χ χstar H → IsFrame e →
      ∃ K₀ B K, KernelSeries (fun j N => C j N (M (r j N))) e K₀ B K ∧
        ∀ n V, Diophantine n → DirichletLayers A χstar n V →
          ∀ θ, K n θ = vec fun a : Fin m × Fin m => dirichletMultiplier A H χstar V n θ a.1 a.2

/-- The kernel of the homogenized Neumann array, with the same dependence of the constants. -/
def RegNeumannKernel.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → ∃ r : ℕ → ℕ → ℕ, ∀ ell : ℝ, 0 < ell → ∃ C : ℕ → ℕ → ℝ → ℝ,
    ∀ (M : ℕ → ℝ) (A : Coeff (D + 1) m) (χ χstar : Corrector (D + 1) m) (H : Tensor (D + 1) m)
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      SmoothCoefficients A → Elliptic ell A → (∀ i, CoefficientBound i (M i) A) → HasCells A χ χstar H → IsFrame e →
      ∃ K₀ B K, KernelSeries (fun j N => C j N (M (r j N))) e K₀ B K ∧ ∀ n V, NeumannLayers A H χstar n V →
        ∀ θ, K n θ = vec fun a : NeumannIndex (D + 1) m × NeumannIndex (D + 1) m =>
          ∑ β, neumannPrefactor H n a.1.1 a.1.2.2 β *
            fderiv ℝ (fun y => affine a.1.2.1 β y + χstar a.1.2.1 β y + V a.1.2.1 β (y, 0)) θ
              (tangent n a.2.1 a.2.2.1) a.2.2.2

/-- In local coordinates of the boundary, and after multiplication with a cutoff function, the means of such a kernel
are the sum of a smooth function and of a series of cones, with centers at points with rational normal. The bounds are
linear in the datum and in finitely many of the bounds `C` for the kernel. -/
def RegLocalForm.Stmt : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ r : ℕ → ℕ, ∀ (Ω : Domain (D + 1)) (U : Set (Point D)) (ψ : Point D → Point (D + 1))
    (φ : Point D → ℝ), BoundaryChart Ω U ψ → ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ (L : ℝ) (c : ℕ → ℝ), ∀ (C : ℕ → ℕ → ℝ) (ι₁ ι₂ : Type) [Fintype ι₁] [Fintype ι₂]
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (K₀ : Point (D + 1) × Point (D + 1) → Vec (ι₁ × ι₂))
      (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → Vec (ι₁ × ι₂))
      (K : Point (D + 1) → Point (D + 1) → Vec (ι₁ × ι₂)) (g : BoundaryInput (D + 1) ι₂),
      IsFrame e → KernelSeries C e K₀ B K → SmoothDatum g →
      ∃ (ι : Type) (_ : Countable ι) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → Vec ι₁)
        (B' : ι → ℝ × Point D → Vec ι₁),
        (∀ i, a i ∈ U ∧ ∃ k, PrimitiveVector k ∧ Ω.normal (ψ (a i)) = direction k) ∧
        ConeSeries L (fun j => c j * (∑ i ∈ Finset.range (r j), ∑ N ∈ Finset.range (r j), |C i N|) *
            chartNorm ψ (tsupport φ) g j) a b F₀ B'
          fun y => φ y • kernelMean K g (Ω.normal (ψ y)) (ψ y)

end BoundaryLayers
