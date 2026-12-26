/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Correctors

/-! Correctors on the fixed domain. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §§4.1–4.2, used in §§5 and 6.3. Applied also to the adjoint. -/
def BdryCorrectorExists.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (χ : Corrector d m) (H : Tensor d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ bc : BoundaryCondition,
      ∃ U, IsBdryCorrector Ω bc A H χ ε U

/-- PROOF §4.1, used in §§5.1, 5.3, 6.1 and 6.3. The constant depends on the fixed domain,
dimensions, ellipticity and finitely many coefficient and cell-corrector seminorms. -/
def BdryDirichletRemainder.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (χ : Corrector d m) (H : Tensor d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m), 0 < ε → ε ≤ 1 →
    IsBdryCorrector Ω .dirichlet A H χ ε U →
    ∀ k β x, x ∈ closure Ω.interior →
      ‖bdryRemainder χ U ε k β x‖ ≤ C * ε ∧
      ‖gradVec (bdryRemainder χ U ε k β) x‖ ≤ C ∧
      (x ∈ Ω.interior →
        ‖gradVec (bdryRemainder χ U ε k β) x‖ ≤ C * (ε / bdryDepth Ω x))

/-- PROOF §4.2, used in §§5.2–5.3 and 6.2–6.3. The constant depends on the fixed
domain, dimensions, ellipticity and finite coefficient, cell and potential seminorms. -/
def BdryNeumannRemainder.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m), 0 < ε → ε ≤ 1 →
    IsBdryCorrector Ω .conormal A H χ ε U →
    ∀ k β x, x ∈ closure Ω.interior →
      ‖bdryRemainder χ U ε k β x‖ ≤ C * ε * bdryLog ε ∧
      ‖gradVec (bdryRemainder χ U ε k β) x‖ ≤ C ∧
      (x ∈ Ω.interior →
        ‖gradVec (bdryRemainder χ U ε k β) x‖ ≤ C * (ε / bdryDepth Ω x))

/-- PROOF §§4.2 and 6.3. Fixed-scale interpolation on a cap, used only for homogeneous
equations with conormal data. The constant depends on the fixed domain, dimensions,
ellipticity and coefficient seminorms, uniformly in the cap center and microscopic scale. -/
def BdryConormalCap.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∃ C > 0, ∀ (ε : ℝ) (q : Point d) (u g : Field d m) (G : ℝ),
      0 < ε → ε ≤ 1 → q ∈ boundary Ω →
      SmoothNear (closure Ω.interior) u → SmoothNear (closure Ω.interior) g →
      EqOn (ellipticOp (oscillating A ε) u) 0 (Ω.interior ∩ Metric.ball q ε) →
      HasBoundaryCondition .conormal (boundary Ω ∩ Metric.ball q ε) Ω.normal
        (oscillating A ε) u g →
      ScaledDerivBound (d + 6) ε (closure Ω.interior ∩ Metric.ball q ε) G g →
      let cap := Ω.interior ∩ Metric.ball q ε
      let f := fun x => Real.sqrt ‖gradVec u x‖
      Integrable f (volume.restrict cap) ∧
        ∀ x ∈ closure Ω.interior ∩ Metric.ball q (ε / 2),
          ‖gradVec u x‖ ≤ C * (((volume cap).toReal⁻¹ * ∫ y in cap, f y) ^ 2 + G)

end BoundaryLayers
