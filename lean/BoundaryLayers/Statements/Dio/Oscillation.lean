/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Torus
public import BoundaryLayers.Defs.Dio.Kappa

/-! Oscillatory averaging on a translated hyperplane in Euclidean coordinates. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

/-- AKMP L421–468 and L1530–1590. The constant depends only on dimension and order.
The plane measure is ordinary Lebesgue measure in the isometric coordinates `z`.
Used in term 3 of PROOF §6.4, including the zeroth-order Neumann datum. -/
def DioOscillation.Stmt : Prop :=
  ∀ (d N : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (n p : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
      (K : Point d → ℝ) (η : Point (d - 1) → ℝ) (ε B : ℝ),
      ‖n‖ = 1 → LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0} →
      0 < dioKappa n → 0 < ε → TorusSmooth K →
      CellJetBound (2 * N + d + 2) B K → ContDiff ℝ ∞ η → HasCompactSupport η →
      Integrable K (torus d) ∧ Integrable η ∧
      Integrable (fun z => ‖iteratedFDeriv ℝ N η z‖) ∧
      Integrable (fun z => K (ε⁻¹ • (p + E z)) * η z) ∧
      |(∫ z, K (ε⁻¹ • (p + E z)) * η z) - average K * ∫ z, η z| ≤
        C * (ε / dioKappa n) ^ N * (∫ z, ‖iteratedFDeriv ℝ N η z‖) * B

/-- The plane averaging step of PROOF §6.4 on a ball of radius `R*a`.
The constant depends only on dimension, order and the fixed enlargement `R`. -/
def DioPlaneAverage.Stmt : Prop :=
  ∀ (d N : ℕ) (R : ℝ), 2 ≤ d → 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ (n p : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
      (K : Point d → ℝ) (η : Point (d - 1) → ℝ) (ε a B M : ℝ),
      ‖n‖ = 1 → LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0} →
      0 < dioKappa n → 0 < ε → 0 < a → 0 ≤ M → TorusSmooth K →
      CellJetBound (2 * N + d + 2) B K → ContDiff ℝ ∞ η →
      tsupport η ⊆ Metric.ball 0 (R * a) →
      (∀ z, a ^ N * ‖iteratedFDeriv ℝ N η z‖ ≤ M) →
      Integrable K (torus d) ∧ Integrable η ∧
      Integrable (fun z => K (ε⁻¹ • (p + E z)) * η z) ∧
      |(∫ z, K (ε⁻¹ • (p + E z)) * η z) - average K * ∫ z, η z| ≤
        C * a ^ (d - 1) * M * B * (ε / (a * dioKappa n)) ^ N

end BoundaryLayers
