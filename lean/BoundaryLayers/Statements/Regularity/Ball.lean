/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Ball
public import BoundaryLayers.Statements.Regularity.Pole

/-! The outputs of the layer problem with finitely many modes, as functions of the normal. -/

@[expose] public section

open Set

noncomputable section

namespace BoundaryLayers

/-- The two outputs near a rational direction: the map from the potential to the flux at the face, and the map from a
flux `T* w` to the tangential gradient. For `ρ > 0` they are smooth in polar coordinates, with bounds which are uniform
up to `ρ = 0`, and their limits at `ρ = 0` are the outputs of the layer in which only the fast potentials are kept. -/
def RegPoleValue.Stmt : Prop :=
  ∀ e : ℕ → ℕ, ∃ (b : ℕ) (e' : ℕ → ℕ), e 0 ≤ b ∧
    ∀ (σ E V F U W G : Type) [Fintype σ] [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (K : ℝ) (Θ Θ' : Set E) (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (o : ℝ × E → LayerOps U W G)
      (a : σ → ℝ × E → ℝ) (τ : σ → ℝ × E → V →L[ℂ] G),
      2 ≤ K → PoleFamily K e Θ slow fast o a τ → IsOpen Θ' → (∀ θ ∈ Θ', Metric.ball θ (K ^ e 0)⁻¹ ⊆ Θ) →
      ∃ (X X' : ℝ × E → U →L[ℂ] U) (Y Y' : F →L[ℂ] F),
        PowerBound (Ioo 0 (K ^ b)⁻¹ ×ˢ Θ') K e' X ∧
        PowerBound (Ioo 0 (K ^ b)⁻¹ ×ˢ Θ') K e'
          (fun x => (o x).tangent.comp ((X' x).comp (ContinuousLinearMap.adjoint (o x).tangent))) ∧
        ∀ x ∈ Ioo 0 (K ^ b)⁻¹ ×ˢ Θ',
          GraphInvariant (o x).generator (X x) ∧ (∀ u, 0 ≤ (inner ℂ u (X x u)).re) ∧
          (∀ u, X' x (X x u) = u ∧ X x (X' x u) = u) ∧
          GraphInvariant ((o (0, x.2)).fastPart fast).generator Y ∧ (∀ f, 0 ≤ (inner ℂ f (Y f)).re) ∧
          (∀ f, Y' (Y f) = f ∧ Y (Y' f) = f) ∧
          ‖X x - fast.comp (Y.comp (ContinuousLinearMap.adjoint fast))‖ ≤ K ^ b * x.1 ∧
          ‖(o x).tangent.comp ((X' x).comp (ContinuousLinearMap.adjoint (o x).tangent)) -
            ((o (0, x.2)).tangent.comp fast).comp
              (Y'.comp (ContinuousLinearMap.adjoint ((o (0, x.2)).tangent.comp fast)))‖ ≤ K ^ b * x.1

/-- The two outputs with modes of length at most `R` are smooth functions of the normal away from the rational
directions of height at most `R`, and smooth in polar coordinates there, with bounds which are powers of `R`. -/
def RegBallPole.Stmt : Prop :=
  ∀ (D m : ℕ) (ell M : ℝ), 1 ≤ D → 0 < ell → 0 ≤ M → ∃ (b : ℕ) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ), 1 ≤ b ∧
    ∀ (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (R : ℕ),
      PhaseAccretive ell M L → IsFrame e → 2 ≤ R →
      PoleBound R b p q e (fun x => ballFlux L R (‖x‖⁻¹ • x)) ∧
      PoleBound R b p q e (fun x => ballGradient L R (‖x‖⁻¹ • x))

end BoundaryLayers
