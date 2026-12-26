/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Rate.Boundary
public import BoundaryLayers.Defs.Cell.Torus
public import BoundaryLayers.Defs.Dio.Graph

/-! Five estimates for a single scalar component of a boundary pairing. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §6.4, first error. Integrate the curved-to-flat corrector comparison.
The geometrical constant depends only on the domain, dimension and enlargement. -/
def RatePatchCompare.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d) (R : ℝ), 2 ≤ d → 0 < R → ∃ C > 0,
    ∀ (p : Point d) (ε a B M : ℝ) (w U V : Point d → ℝ),
      ε ∈ Ioc 0 1 → ε ≤ a → 0 ≤ B → 0 ≤ M →
      Continuous w → tsupport w ⊆ Metric.ball p (R * a) →
      ContinuousOn U (boundary Ω) → ContinuousOn V (boundary Ω) →
      (∀ x ∈ boundary Ω ∩ Metric.ball p (R * a), |w x| ≤ M ∧
        |U x - V x| ≤ B * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a)) →
      Integrable (w * U) (surface Ω) ∧ Integrable (w * V) (surface Ω) ∧
      |(∫ x, w x * U x ∂surface Ω) - (∫ x, w x * V x ∂surface Ω)| ≤
        C * a ^ (d - 1) * M * B * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a)

/-- PROOF §6.4, second error. Freeze the slow variable and evaluate the fast phase
on the tangent plane. The chart Hessian bound and slow Lipschitz bound are
separate. The graph Jacobian error is included at this step. -/
def RatePatchFreeze.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d) (R L : ℝ), 2 ≤ d → 1 ≤ R → 0 ≤ L → ∃ C > 0,
    ∀ (p : Point d) (ρ ε a B M : ℝ)
      (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
      (w : Point d → ℝ) (K : Point d → Point d → ℝ),
      p ∈ boundary Ω → ε ∈ Ioc 0 1 → ε ≤ a → R * a ≤ ρ → a ≤ 1 →
      0 ≤ B → 0 ≤ M →
      BoundaryGraph Ω.interior p (Ω.normal p) ρ E h →
      (∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L) →
      Continuous w → tsupport w ⊆ Metric.ball p (R * a) →
      (∀ x ∈ boundary Ω, |w x| ≤ M) →
      ContinuousOn (fun x => K x (ε⁻¹ • x)) (boundary Ω) → Continuous (K p) →
      (∀ x ∈ boundary Ω, ∀ θ, |K x θ| ≤ B ∧ |K x θ - K p θ| ≤ B * dist x p) →
      (∀ θ θ', |K p θ - K p θ'| ≤ B * dist θ θ') →
      let G := dioGraphPoint p (Ω.normal p) E h
      Integrable (fun x => w x * K x (ε⁻¹ • x)) (surface Ω) ∧
      Integrable (fun z => w (G z) * K p (ε⁻¹ • (p + E z))) ∧
      |(∫ x, w x * K x (ε⁻¹ • x) ∂surface Ω) -
        (∫ z, w (G z) * K p (ε⁻¹ • (p + E z)))| ≤
        C * a ^ (d - 1) * M * B * ratePatchWeight ε a

/-- PROOF §6.4, third error. Quantitative averaging on the plane at a good witness.
The constant only uses dimension, derivative order and enlargement. -/
def RatePatchAverage.Stmt : Prop :=
  ∀ (d N : ℕ) (R : ℝ), 2 ≤ d → 0 < R → ∃ C > 0,
    ∀ (n p : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
      (K : Point d → ℝ) (η : Point (d - 1) → ℝ) (ε δ a B M : ℝ),
      ‖n‖ = 1 → LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0} →
      0 < dioKappa n → ε ∈ Ioc 0 1 → 0 < δ → δ < 1 / 4 → 0 < a →
      ε ^ (1 - δ) ≤ 2 * a * dioKappa n → 0 ≤ M →
      TorusSmooth K → CellJetBound (2 * N + d + 2) B K →
      ContDiff ℝ ∞ η → tsupport η ⊆ Metric.ball 0 (R * a) →
      (∀ z, a ^ N * ‖iteratedFDeriv ℝ N η z‖ ≤ M) →
      Integrable K (torus d) ∧ Integrable η ∧
      Integrable (fun z => η z * K (ε⁻¹ • (p + E z))) ∧
      |(∫ z, η z * K (ε⁻¹ • (p + E z))) - average K * (∫ z, η z)| ≤
        C * a ^ (d - 1) * M * B * ε ^ ((N : ℝ) * δ)

/-- PROOF §6.4, fourth error. Return the frozen mean to the surface.
The constant uses dimension, enlargement and the chart Hessian bound. -/
def RatePatchReturn.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d) (R L : ℝ), 2 ≤ d → 1 ≤ R → 0 ≤ L → ∃ C > 0,
    ∀ (p : Point d) (ρ a M c : ℝ) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
      (h : Point (d - 1) → ℝ) (w : Point d → ℝ),
      p ∈ boundary Ω → 0 < a → R * a ≤ ρ → 0 ≤ M →
      BoundaryGraph Ω.interior p (Ω.normal p) ρ E h →
      (∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L) →
      Continuous w → tsupport w ⊆ Metric.ball p (R * a) →
      (∀ x ∈ boundary Ω, |w x| ≤ M) →
      let G := dioGraphPoint p (Ω.normal p) E h
      Integrable w (surface Ω) ∧ Integrable (fun z => w (G z)) ∧
      |c * (∫ z, w (G z)) - c * (∫ x, w x ∂surface Ω)| ≤
        C * a ^ (d - 1) * M * |c| * a ^ 2

/-- PROOF §6.4, fifth error. Replace the frozen effective factor by the actual
one using its surface modulus. The comparison is only required almost everywhere
on the patch. The constant uses the domain, dimension, order and enlargement. -/
def RatePatchMean.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d) (R α : ℝ), 2 ≤ d → 0 < R → 0 < α → α < 1 → ∃ C > 0,
    ∀ (p : Point d) (a B M c : ℝ) (w V : Point d → ℝ),
      0 < a → 0 ≤ B → 0 ≤ M →
      Continuous w → tsupport w ⊆ Metric.ball p (R * a) →
      (∀ x ∈ boundary Ω, |w x| ≤ M) →
      MemLp V ⊤ (surface Ω) →
      (∀ᵐ x ∂surface Ω, x ∈ Metric.ball p (R * a) → |V x - c| ≤ B * dist x p ^ α) →
      Integrable (w * V) (surface Ω) ∧
      |c * (∫ x, w x ∂surface Ω) - (∫ x, w x * V x ∂surface Ω)| ≤
        C * a ^ (d - 1) * M * B * a ^ α

end BoundaryLayers
