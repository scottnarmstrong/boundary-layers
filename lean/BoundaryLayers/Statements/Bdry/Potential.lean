/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Potential

/-! Whole-space skew potential estimates for the Neumann energy expansion. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §5.2, used for the convolution estimate and its distributional identity.
The constant depends only on dimension. -/
def BdryKernelBounds.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C > 0,
    LocallyIntegrable (bdryLaplaceGradient : Point d → Point d) volume ∧
    ContDiffOn ℝ ∞ (bdryLaplaceGradient : Point d → Point d) ({0}ᶜ : Set (Point d)) ∧
    ∀ x : Point d, x ≠ 0 →
      ‖bdryLaplaceGradient x‖ ≤ C * ‖x‖ ^ (1 - (d : ℝ)) ∧
      ‖fderiv ℝ bdryLaplaceGradient x‖ ≤ C * ‖x‖ ^ (-(d : ℝ))

/-- PROOF §5.2, used to differentiate the skew potential in distributions.
The sign is for the kernel of the positive-divergence Laplacian. -/
def BdryKernelDivergence.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ f : Point d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    let I := fun x => fderiv ℝ f x (bdryLaplaceGradient x)
    Integrable I ∧ (∫ x, I x) = -f 0

/-- PROOF §5.2. Used for the contribution of the boundary corrector remainder
to the potential. The constant depends on the domain and dimension. -/
def BdryDepthPotential.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ (x : Point d) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let f := fun y => dist x y ^ (1 - (d : ℝ)) * min 1 (ε / bdryDepth Ω y)
      Integrable f (bulk Ω) ∧ (∫ y, f y ∂bulk Ω) ≤ C * ε * (bdryLog ε) ^ 2

/-- PROOF §5.2. Weak divergence of the literal skew potential of a smooth bounded
domain flux with zero divergence and zero normal component. Used in the energy test. -/
def BdrySkewIdentity.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d), 2 ≤ d →
    ∀ B : FluxField d m, SmoothNear (closure Ω.interior) B →
      EqOn (fluxDiv B) 0 Ω.interior → EqOn (normalFlux Ω.normal B) 0 (boundary Ω) →
      (∀ l i x, Integrable (fun y =>
        bdryLaplaceGradient (x - y) l • fluxRow B i y -
          bdryLaplaceGradient (x - y) i • fluxRow B l y) (bulk Ω)) ∧
      (∀ l i, AEStronglyMeasurable (bdrySkewPotential Ω B l i) volume ∧
        bdrySkewPotential Ω B l i = -bdrySkewPotential Ω B i l) ∧
      ∀ i (v : Field d m), ContDiff ℝ ∞ v → HasCompactSupport v →
        let lhs := fun x => inner ℝ (fluxRow B i x) (v x)
        let rhs := fun x => ∑ l, inner ℝ (bdrySkewPotential Ω B l i x) (derivCoord l v x)
        Integrable lhs (bulk Ω) ∧ Integrable rhs ∧
          (∫ x, lhs x ∂bulk Ω) = -(∫ x, rhs x)

/-- PROOF §5.2, used in the Neumann energy test. The constant depends on the fixed
domain, dimensions, ellipticity and finite coefficient, corrector and potential
seminorms. The estimate is global, including points on the boundary. -/
def BdryPotentialBound.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (ell : ℝ)
    (χ : Corrector d m) (H : Tensor d m) (Φ : FluxPotential d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A H χ Φ →
    ∃ C > 0, ∀ (ε : ℝ) (U : Corrector d m), 0 < ε → ε ≤ 1 →
      IsBdryCorrector Ω .conormal A H χ ε U →
      ∀ k β l i x, ‖bdrySkewPotential Ω (bdryFluxDefect A H U ε k β) l i x‖ ≤
        C * ε * (bdryLog ε) ^ 2

end BoundaryLayers
