/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Limit

/-! For a fixed smooth input the outputs of the layer problem, as functions of the normal, are a smooth function plus a
rapidly convergent sum of cones at the rational directions. -/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- The function `T` on the unit sphere of `ℝ ^ (D + 1)`, with values in the arrays of Fourier coefficients, is the sum
of `K₀` and of the cones with profiles `B k` at the rational directions `k`. The function `K₀` and the profiles are
smooth in every Sobolev norm `s`, and the profiles decrease faster than every power `N` of the height. The number `C s j
N` bounds the derivatives of order `j`. -/
structure SphereSeries {D : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (C : ℕ → ℕ → ℕ → ℝ)
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (K₀ : Point (D + 1) → PhaseSeq (D + 1) F)
    (B : (Fin (D + 1) → ℤ) → ℝ × Point D → PhaseSeq (D + 1) F) (T : Point (D + 1) → PhaseSeq (D + 1) F) : Prop where
  smooth : ∀ s : ℕ, ∃ K₀' : Point (D + 1) → PhaseSeq (D + 1) F,
    (∀ x, PhaseRep 1 s (K₀ x) (K₀' x)) ∧ ContDiffOn ℝ ∞ K₀' (shell (D + 1)) ∧
    ∀ j, ∀ x ∈ shell (D + 1), ‖iteratedFDeriv ℝ j K₀' x‖ ≤ C s j 0
  profile : ∀ (s : ℕ) (k : Fin (D + 1) → ℤ), PrimitiveVector k → ∃ B' : ℝ × Point D → PhaseSeq (D + 1) F,
    (∀ z, PhaseRep 1 s (B k z) (B' z)) ∧ ∀ N, ConeProfile (fun j => C s j N * (‖lattice k‖ ^ N)⁻¹) B'
  support : ∀ k, PrimitiveVector k → ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → B k z = 0
  hasSum : ∀ x, ‖x‖ = 1 → HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
    capCone (direction k.1) (e k.1) (B k.1) x) (T x - K₀ x)

/-- The limits of the outputs with finitely many modes have this structure, for every input `x` with rapidly decreasing
coefficients. The constants depend on the coefficient and on the input only through the bounds `M` of their
derivatives. -/
def RegOutputs.Stmt : Prop :=
  ∀ (D m : ℕ) (ell : ℝ) (M : ℕ → ℝ), 1 ≤ D → 0 < ell → ∃ C : ℕ → ℕ → ℕ → ℝ,
    ∀ (A : Coeff (D + 1) m) (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)),
      SmoothCoefficients A → Elliptic ell A → (∀ r, CoefficientBound r (M r) A) → PhaseKernelRep A 1 0 L → IsFrame e →
      (∀ x : PhaseSeq (D + 1) (PhaseVec (Fin m)), (∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ M s) →
        ∃ K₀ B T, SphereSeries C e K₀ B T ∧
          ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballFlux L R n x) atTop (𝓝 (T n))) ∧
      ∀ x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m), (∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ M s) →
        ∃ K₀ B T, SphereSeries C e K₀ B T ∧
          ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 (T n))

end BoundaryLayers
