/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Dio.Graph
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Quantitative use of the common graph and surface measure. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- AKMP L1434–1450. Chart coverage and the quadratic phase and area errors.
The chart's second derivative bound is `M`. Used in PROOF §§6.3 and 6.4. -/
def DioGraphGeometry.Stmt : Prop :=
  ∀ (Ω : Domain d) (p : Point d) (ρ M : ℝ) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ), p ∈ boundary Ω → 0 < ρ → 0 ≤ M →
    BoundaryGraph Ω.interior p (Ω.normal p) ρ E h →
    (∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ M) →
    let G := dioGraphPoint p (Ω.normal p) E h
    (∀ r : ℝ, 0 < r → r ≤ ρ →
      boundary Ω ∩ Metric.ball p r ⊆ G '' Metric.ball 0 r) ∧
    (G '' Metric.ball 0 ρ ⊆ boundary Ω) ∧
    ∀ z ∈ Metric.ball 0 ρ, ∀ ε : ℝ, 0 < ε →
      ‖ε⁻¹ • G z - ε⁻¹ • (p + E z)‖ ≤ M * ‖z‖ ^ 2 / (2 * ε) ∧
      1 ≤ dioGraphJacobian h z ∧
      dioGraphJacobian h z - 1 ≤ M ^ 2 * ‖z‖ ^ 2 / 2

/-- AKMP L1489–1516 and L1611–1618. Keep the slow weight on the graph while
replacing the amplitude by its planar value. Used in terms 2 and 5 of PROOF §6.4.
The area error uses the supplied height Hessian bound `M`. -/
def DioGraphIntegralError.Stmt : Prop :=
  2 ≤ d → ∀ (Ω : Domain d) (p : Point d) (ρ r M B e : ℝ)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
    (w A : Point d → ℝ) (K : Point (d - 1) → ℝ),
    p ∈ boundary Ω → 0 < r → r ≤ ρ → 0 ≤ M → 0 ≤ B → 0 ≤ e →
    BoundaryGraph Ω.interior p (Ω.normal p) ρ E h →
    (∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 2 h z‖ ≤ M) →
    Continuous w → tsupport w ⊆ Metric.ball p r →
    ContinuousOn A (boundary Ω) → Continuous K →
    let G := dioGraphPoint p (Ω.normal p) E h
    (∀ z ∈ Metric.ball 0 r, |A (G z)| ≤ B ∧ |A (G z) - K z| ≤ e) →
    Integrable (fun x => w x * A x) (surface Ω) ∧
    Integrable (fun z => w (G z) * K z) ∧
    |(∫ x, w x * A x ∂surface Ω) - ∫ z, w (G z) * K z| ≤
      (e + B * M ^ 2 * r ^ 2 / 2) * ∫ z, |w (G z)|

/-- AKMP L1566–1589. The pulled-back weight has scaled pointwise derivative
bounds on the plane. The constant depends on dimension, order and the chart bounds.
Used by the plane averaging step of PROOF §6.4. -/
def DioPulledWeight.Stmt : Prop :=
  ∀ (N : ℕ) (R M : ℝ), 0 < R → 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ (p n : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
      (a B A : ℝ) (ψ v : Point d → ℝ), 0 < a → a ≤ 1 → 0 ≤ A → 0 ≤ B →
      ‖n‖ = 1 → LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0} →
      ContDiff ℝ ∞ h →
      (∀ j : ℕ, 1 ≤ j → j ≤ N →
        ∀ z ∈ Metric.ball 0 (R * a), ‖iteratedFDeriv ℝ j h z‖ ≤ M) →
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Metric.ball p (R * a) →
      ScaledDerivBound N a (tsupport ψ) A ψ →
      let G := dioGraphPoint p n E h
      let T := (G '' univ) ∩ tsupport ψ
      SmoothNear T v → ScaledDerivBound N a T B v →
      let η := fun z => ψ (G z) * v (G z)
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 (R * a) ∧
        ∀ j ≤ N, ∀ z, a ^ j * ‖iteratedFDeriv ℝ j η z‖ ≤ C * A * B

end BoundaryLayers
