/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
public import BoundaryLayers.Statements.Regularity.Series

/-! Finite derivative bounds for the kernel construction. -/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Order

/-- The two finite outputs have fixed pole exponents. A dyadic budget for the operator
norm and inverse ellipticity enlarges the scale used in the bounds. -/
def BallPole : Prop :=
  ∀ D m : ℕ, 1 ≤ D → ∃ (b : ℕ) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ), 1 ≤ b ∧
    ∀ (ell M : ℝ) (a : ℕ), 0 < ell → max ell⁻¹ M ≤ (2 : ℝ) ^ a →
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (R : ℕ),
      PhaseAccretive ell M L → IsFrame e → 2 ≤ R →
      PoleBound (2 ^ a * R) b p q e (fun x => ballFlux L R (‖x‖⁻¹ • x)) ∧
      PoleBound (2 ^ a * R) b p q e (fun x => ballGradient L R (‖x‖⁻¹ • x))

/-- The series estimate for a specified table of decay orders and constants. -/
def SeriesEstimate (D b : ℕ)
    (r : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ)
    (c : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℝ) : Prop :=
    let C := fun p q (δ : ℕ → ℝ) j N =>
      c p q j N * (1 + ∑ i ∈ Finset.range (r p q j N + 1), |δ i|)

    ∀ (S W : Type) (V : S → Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [∀ s, NormedAddCommGroup (V s)] [∀ s, NormedSpace ℝ (V s)] [∀ s, CompleteSpace (V s)]
      (ι : ∀ s, V s →L[ℝ] W) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
      (p : S → ℕ → ℕ) (q : S → ℕ → ℕ → ℕ) (δ : S → ℕ → ℝ) (F : ℕ → ∀ s, Point (D + 1) → V s)
      (G : ℕ → Point (D + 1) → W),
      IsFrame e → (∀ s, Function.Injective (ι s)) → (∀ i s x, ι s (F i s x) = G i x) →
      (∀ i s, PoleBound ((2 : ℝ) ^ (i + 1)) b (p s) (q s) e (F i s)) →
      (∀ s x, ‖x‖ = 1 → ‖F 0 s x‖ ≤ δ s 0) →
      (∀ s N i x, ‖x‖ = 1 → ‖F (i + 1) s x - F i s x‖ ≤ δ s N * (((2 : ℝ) ^ (i + 1)) ^ N)⁻¹) →
      ∃ (K₀ : Point (D + 1) → W) (B : (Fin (D + 1) → ℤ) → ℝ × Point D → W)
        (K₀' : ∀ s, Point (D + 1) → V s) (B' : ∀ s, (Fin (D + 1) → ℤ) → ℝ × Point D → V s),
        (∀ s x, ι s (K₀' s x) = K₀ x) ∧ (∀ s k z, ι s (B' s k z) = B k z) ∧
        ∀ s,
          ContDiffOn ℝ ∞ (K₀' s) (shell (D + 1)) ∧
          (∀ j, ∀ x ∈ shell (D + 1), ‖iteratedFDeriv ℝ j (K₀' s) x‖ ≤ C (p s) (q s) (δ s) j 0) ∧
          (∀ k, PrimitiveVector k → ∀ N, ConeProfile (fun j =>
              C (p s) (q s) (δ s) j N * (‖lattice k‖ ^ N)⁻¹) (B' s k)) ∧
          (∀ k, PrimitiveVector k → ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → B' s k z = 0) ∧
          ∀ x, ‖x‖ = 1 → ∃ L : V s, Tendsto (fun i => F i s x) atTop (𝓝 L) ∧
            HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
              capCone (direction k.1) (e k.1) (B' s k.1) x) (L - K₀' s x)

/-- A common decomposition of the output sequence in all the spaces. Each estimate is
bounded by a fixed multiple of one plus a finite sum of decay bounds. -/
def Series : Prop :=
  ∀ D b : ℕ, 1 ≤ D → 1 ≤ b → ∃ (r : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ)
      (c : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℝ),
    (∀ p q j N, 0 ≤ c p q j N) ∧ SeriesEstimate D b r c

/-- The limits of both finite outputs have a common decomposition for each input.
Each bound uses one finite coefficient order and one input Sobolev norm bound. -/
def Outputs : Prop :=
  ∀ D m : ℕ, 1 ≤ D → ∃ r : ℕ → ℕ → ℕ → ℕ,
    ∀ ell : ℝ, 0 < ell → ∃ C : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ,
    ∀ M X : ℕ → ℝ,
    ∀ (A : Coeff (D + 1) m) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      SmoothCoefficients A → Elliptic ell A → (∀ r, CoefficientBound r (M r) A) → PhaseKernelRep A 1 0 L → IsFrame e →
      (∀ x : PhaseSeq (D + 1) (PhaseVec (Fin m)), (∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ X s) →
        ∃ K₀ B T, SphereSeries (fun s j N => C s j N (M (r s j N)) (X (r s j N))) e K₀ B T ∧
          ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballFlux L R n x) atTop (𝓝 (T n))) ∧
      ∀ x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m), (∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ X s) →
        ∃ K₀ B T, SphereSeries (fun s j N => C s j N (M (r s j N)) (X (r s j N))) e K₀ B T ∧
          ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 (T n))

/-- The finite sum used to bound a Fourier synthesis derivative. -/
def synthesisTable (D : ℕ) (c : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ) (j N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * c i * |C (j + (D + 1) + 2) (j - i) N|

/-- The synthesis estimate for a fixed dimension and a fixed table of Fourier constants. -/
def SynthesisAt (D : ℕ) (c : ℕ → ℝ) : Prop :=
    ∀ C : ℕ → ℕ → ℕ → ℝ, let C' := synthesisTable D c C
    ∀ (F W : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ell : F →ₗ[ℝ] W) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (K₀ : Point (D + 1) → PhaseSeq (D + 1) F)
    (B : (Fin (D + 1) → ℤ) → ℝ × Point D → PhaseSeq (D + 1) F) (T : Point (D + 1) → PhaseSeq (D + 1) F),
    (∀ x, ‖ell x‖ ≤ ‖x‖) → IsFrame e → SphereSeries C e K₀ B T →
    ∃ K₁ B₁, KernelSeries C' e K₁ B₁ fun x y => ell (phaseSynthesis (T x) y)

/-- Fourier synthesis uses derivatives through order `j` in one Sobolev space for
each output estimate of order `j`. -/
def Synthesis : Prop :=
  ∀ D : ℕ, ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ SynthesisAt D c

/-- The finite sums used to bound the three kernel operations. -/
def algebraTable (G : ℕ → ℝ) (C C' : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (j N : ℕ) : ℝ :=
  let A := fun n => (n.factorial : ℝ) * (∑ l ∈ Finset.range (n + 1), |c l|) * G n ^ n
  |C j N| + |C' j N| +
    (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * |C (j - i) N|) +
    (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c i| * |C (j - i) 0|) + |c j|

/-- The three kernel operations for a fixed dimension and fixed cap coordinate bounds. -/
def KernelAlgebraAt (D : ℕ) (G : ℕ → ℝ) : Prop :=
    ∀ (C C' : ℕ → ℕ → ℝ) (c : ℕ → ℝ), let C'' := algebraTable G C C' c
    ∀ (W W' : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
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

/-- Addition, smooth multiplication, and insertion of a smooth function use finite sums
of the input derivative bounds. -/
def KernelAlgebra : Prop :=
  ∀ D : ℕ, ∃ G : ℕ → ℝ, (∀ n, 1 ≤ G n) ∧ KernelAlgebraAt D G

end BoundaryLayers.Order
