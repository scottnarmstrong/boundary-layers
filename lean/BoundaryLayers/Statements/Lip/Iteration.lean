/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lip.Local

/-! Affine fitting and the finite excess iteration of PROOF §2.3. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §2.3, used in the affine fit and its slope comparison. Quantitative
nondegeneracy of an affine map on a cap. The constant depends on Ω and d. -/
def LipAffineNorm.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ {m : ℕ} (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (p : Point d) (r : ℝ), p ∈ closure D → LipRadius D r →
      ∀ (c : Value m) (B : Point d →L[ℝ] Value m),
        let μ := volume.restrict (lipCap D p r)
        let v := fun x => c + B (x - p)
        MemLp v 2 μ ∧
        ‖c‖ + r * ‖B‖ ≤ C * r ^ (-(d : ℝ) / 2) * normLp 2 μ v

/-- PROOF §2.3, used in the excess recurrence. The least-squares affine fit
exists in the constrained finite-dimensional subspace. No constant is used. -/
def LipLeastSquares.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
    2 ≤ d → InDomainClass Ω D n →
    ∀ (bc : BoundaryCondition) (H : Tensor d m) (p : Point d) (r : ℝ) (u : Field d m),
      p ∈ closure D → LipRadius D r → MemLp u 2 (volume.restrict (lipCap D p r)) →
      ∃ (c : Value m) (B : Point d →L[ℝ] Value m),
        LipAffine bc D n H p c B ∧
        ∀ (t : Value m) (L : Point d →L[ℝ] Value m), LipAffine bc D n H p t L →
          lipExcess D p r u c B ≤ lipExcess D p r u t L

/-- PROOF §2.3. The excess recurrence for any choice of fits at the two scales.
The constants depend on Ω, d, m, ell and the order-(2d+6) coefficient bound. -/
def LipExcessStep.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 16 ∧ 0 < C ∧
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (χ χstar : Corrector d m) (H : Tensor d m), HasCells A χ χstar H →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (p : Point d) (r ε : ℝ) (f : Value m) (u : Field d m),
        LipRadius D r → LipCenter bc D p r → 0 < ε → ε ≤ r / 2 →
        ConstantPatch bc D n p r (oscillating A ε) f u →
        ∀ (c c' : Value m) (B B' : Point d →L[ℝ] Value m),
          LipAffine bc D n H p c B → LipAffine bc D n H p c' B' →
          (∀ t L, LipAffine bc D n H p t L →
            lipExcess D p r u c B ≤ lipExcess D p r u t L) →
          (∀ t L, LipAffine bc D n H p t L →
            lipExcess D p (θ * r) u c' B' ≤ lipExcess D p (θ * r) u t L) →
          let X := lipExcess D p r u c B
          let Y := lipExcess D p (θ * r) u c' B'
          Y ≤ X / 2 + C * (Real.sqrt (ε / r) + lipCurvature D p r) * (X + ‖B‖) +
            C * r * ‖f‖ ∧
          ‖B'‖ ≤ ‖B‖ + C * X

/-- PROOF §2.3, used to iterate the excess step. Discrete form of SLN L9834–9856.
The constant depends only on the slope-increment bound and the sum of errors. -/
def LipFiniteIteration.Stmt : Prop :=
  ∀ K E : ℝ, 0 ≤ K → 0 ≤ E → ∃ C > 0,
    ∀ (N : ℕ) (X P e g : ℕ → ℝ),
      (∀ j ≤ N, 0 ≤ X j ∧ 0 ≤ P j) →
      (∀ j < N, 0 ≤ e j ∧ 0 ≤ g j) →
      (∑ j ∈ Finset.range N, e j) ≤ E →
      (∀ j < N, X (j + 1) ≤ X j / 2 + e j * (X j + P j) + g j) →
      (∀ j < N, P (j + 1) ≤ P j + K * X j) →
      ∀ j ≤ N, X j + P j ≤ C * (X 0 + P 0 + ∑ k ∈ Finset.range N, g k)

/-- PROOF §2.3, used by the all-scale estimate to transfer from boundary to interior
balls. Constants depend on Ω, d, m, ell and the order-(2d+6) bound. The scale t is at
least the microscopic radius and the input radius is in the allowed range. -/
def LipCenteredOscillation.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (p : Point d) (r t ε : ℝ) (f : Value m) (u : Field d m),
        LipRadius D r → LipCenter bc D p r → 0 < ε → ε ≤ t → t ≤ r →
        ConstantPatch bc D n p r (oscillating A ε) f u →
        ∀ c : Value m, (bc = .dirichlet → c = 0) →
          let μ := volume.restrict (lipCap D p r)
          MemLp (fun x => u x - c) 2 μ ∧
          ∃ c' : Value m, (bc = .dirichlet → c' = 0) ∧
            LpBound 2 (volume.restrict (lipCap D p t)) (fun x => u x - c')
              (C * t ^ (1 + (d : ℝ) / 2) *
                (r ^ (-1 - (d : ℝ) / 2) * normLp 2 μ (fun x => u x - c) + r * ‖f‖))

/-- PROOF §2.3, used in §§3.1–3.3, 4.1, 6.3 and 7.2–7.4. Pointwise bounds on the
inner closure-side patch, with either a value norm or the gradient norm. A constant
source costs r times its size. Constants depend on Ω, d, m, ell and the order-(2d+6) bound.
Taking A to be the transposed tensor gives the adjoint version. -/
def LipPatchLipschitz.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (p : Point d) (r ε : ℝ) (f : Value m) (u : Field d m),
        p ∈ closure D → LipRadius D r → 0 < ε →
        ConstantPatch bc D n p r (oscillating A ε) f u →
        let μ := volume.restrict (lipCap D p r)
        MemLp (gradVec u) 2 μ ∧
        (∀ y ∈ lipCap (closure D) p (r / 2),
          ‖gradVec u y‖ ≤ C *
            (r ^ (-(d : ℝ) / 2) * normLp 2 μ (gradVec u) + r * ‖f‖)) ∧
        ∀ c : Value m, LipShift bc D p r c →
          MemLp (fun x => u x - c) 2 μ ∧
          ∀ y ∈ lipCap (closure D) p (r / 2),
            ‖gradVec u y‖ ≤ C *
              (r ^ (-1 - (d : ℝ) / 2) * normLp 2 μ (fun x => u x - c) + r * ‖f‖)

end BoundaryLayers
