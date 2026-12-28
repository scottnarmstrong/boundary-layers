/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole
public import Mathlib.Topology.MetricSpace.Thickening

/-! Passing through a rational direction. In all statements the exponents depend only on the exponents of the
hypotheses. -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- One slow mode. There is a smooth family of invariant spaces of solutions, parametrized by the potential `v` of the
mode `j`, whose other potentials are of order `ρ`. Its flux is `ρ` times the flux `Λ v` in the mode `j`, plus fast
fluxes of order `ρ`, plus terms of order `ρ²`. For `ρ > 0` these solutions decay. -/
def RegSlowColumns.Stmt : Prop :=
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
      ∀ j : σ, ∃ (P Q : ℝ × E → V →L[ℂ] U) (Λ : ℝ × E → V →L[ℂ] V) (R : ℝ × E → V →L[ℂ] F) (g : ℝ × E → V →L[ℂ] V),
        PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' P ∧
        PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' Q ∧
        PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' Λ ∧
        PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' R ∧
        ∀ x ∈ Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ',
          (∀ v, (K ^ b)⁻¹ * ‖v‖ ^ 2 ≤ (inner ℂ v (Λ x v)).re) ∧
          (∀ v, ContinuousLinearMap.adjoint (slow j) (P x v) = 0) ∧
          (∀ v, (o x).generator (slow j v + (x.1 : ℂ) • P x v,
              (x.1 : ℂ) • (slow j (Λ x v) + fast (R x v) + (x.1 : ℂ) • Q x v)) =
            (slow j (g x v) + (x.1 : ℂ) • P x (g x v),
              (x.1 : ℂ) • (slow j (Λ x (g x v)) + fast (R x (g x v)) + (x.1 : ℂ) • Q x (g x v)))) ∧
          (0 < x.1 → Decays (g x))

/-- The fast modes, for a family of layers with an arbitrary parameter. At the points of `Z` the slow modes have no
tangential frequency. There is a smooth family of invariant spaces of decaying solutions near `Z`, parametrized by the
fast potentials `f`. The slow fluxes `H` vanish on `Z`, and the space at a point of `Z` depends only on the layer there.
With the normal as parameter and `Z` a single rational direction, the family is smooth in the normal. -/
def RegFastContinuation.Stmt : Prop :=
  ∀ e : ℕ → ℕ, ∃ (b : ℕ) (e' : ℕ → ℕ), e 0 ≤ b ∧
    ∀ (σ E V F U W G : Type) [Fintype σ] [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (K : ℝ) (S Z : Set E) (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (o : E → LayerOps U W G) (a : σ → E → ℝ),
      2 ≤ K → PoleSplit slow fast → (Fintype.card σ : ℝ) ≤ K → IsOpen S → (∀ x ∈ S, (o x).IsLayer K) →
      PowerBound S K e (fun x => (o x).normal) → PowerBound S K e (fun x => (o x).tangent) →
      PowerBound S K e (fun x => (o x).phase) → PowerBound S K e (fun x => (o x).embed) →
      PowerBound S K e (fun x => (o x).coeff) →
      (∀ x ∈ Z, Metric.ball x (K ^ e 0)⁻¹ ⊆ S) →
      (∀ x ∈ Z, (∀ j v, (o x).tangent (slow j v) = 0) ∧
        (∀ j v, (o x).phase (slow j v) = (Complex.I * (a j x : ℂ)) • slow j v) ∧
        (∀ j v f, inner ℂ (slow j v) ((o x).phase (fast f)) = 0) ∧
        ∀ f, K⁻¹ * ‖f‖ ≤ ‖(o x).tangent (fast f)‖) →
      ∃ (P H : E → F →L[ℂ] U) (X g : E → F →L[ℂ] F),
        PowerBound (Metric.thickening (K ^ b)⁻¹ Z) K e' P ∧ PowerBound (Metric.thickening (K ^ b)⁻¹ Z) K e' H ∧
        PowerBound (Metric.thickening (K ^ b)⁻¹ Z) K e' X ∧
        (∀ x ∈ Z, H x = 0) ∧ (∀ x ∈ Z, ∀ x' ∈ Z, o x = o x' → P x = P x' ∧ X x = X x') ∧
        ∀ x ∈ Metric.thickening (K ^ b)⁻¹ Z,
          (∀ f, (K ^ b)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X x f)).re) ∧
          (∀ f, ContinuousLinearMap.adjoint fast (P x f) = 0 ∧ ContinuousLinearMap.adjoint fast (H x f) = 0) ∧
          (∀ f, (o x).generator (fast f + P x f, fast (X x f) + H x f) =
            (fast (g x f) + P x (g x f), fast (X x (g x f)) + H x (g x f))) ∧
          ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • g x)‖ ≤ K ^ b * Real.exp (-(t * (K ^ b)⁻¹))

/-- The fast modes. There is a smooth family of invariant spaces of decaying solutions, parametrized by the fast
potentials `f`. Their slow fluxes are of order `ρ`. At `ρ = 0` the space does not depend on the direction. -/
def RegFastColumns.Stmt : Prop :=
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
      ∃ (P Q : ℝ × E → F →L[ℂ] U) (X : ℝ × E → F →L[ℂ] F) (g : ℝ × E → F →L[ℂ] F) (P₀ : F →L[ℂ] U) (X₀ : F →L[ℂ] F),
        PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' P ∧
        PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' Q ∧
        PowerBound (Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ') K e' X ∧
        (∀ θ ∈ Θ', P (0, θ) = P₀ ∧ X (0, θ) = X₀) ∧
        ∀ x ∈ Ioo (-(K ^ b)⁻¹) (K ^ b)⁻¹ ×ˢ Θ',
          (∀ f, (K ^ b)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X x f)).re) ∧
          (∀ f, ContinuousLinearMap.adjoint fast (P x f) = 0 ∧ ContinuousLinearMap.adjoint fast (Q x f) = 0) ∧
          (∀ f, (o x).generator (fast f + P x f, fast (X x f) + (x.1 : ℂ) • Q x f) =
            (fast (g x f) + P x (g x f), fast (X x (g x f)) + (x.1 : ℂ) • Q x (g x f))) ∧
          Decays (g x)

end BoundaryLayers
