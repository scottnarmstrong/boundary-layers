/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Cover
public import BoundaryLayers.Statements.Dio.Moments
public import BoundaryLayers.Statements.Dio.Partition

/-! The ball cover used for the rates. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

open Classical in
/-- PROOF §6.4. The cover, cutoffs, overlap and two rate bounds at any scale.
Constants depend on the domain and loss, with cutoff constants for each derivative order. -/
def DioRateCover.Stmt : Prop :=
  2 ≤ d → ∀ (Ω : Domain d) (δ : ℝ), 0 < δ → δ < 1 / 4 →
    ∃ A V W : ℝ, ∃ B : ℕ, ∃ J : ℕ → ℝ,
      0 < A ∧ 0 < V ∧ 0 < W ∧ 0 < B ∧ (∀ j, 0 < J j) ∧
      ∀ good : Set (Point d), (∀ᵐ x ∂surface Ω, x ∈ good) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let h := ε ^ (1 - δ)
        ∃ P : DioCoverData Ω good h A, ∃ ψ : Point d → Point d → ℝ,
          (∃ U : Set (Point d), IsOpen U ∧ boundary Ω ⊆ U ∧
            ∀ y ∈ U, (∑ x ∈ P.centers, ψ x y) = 1) ∧
          (∀ x ∈ P.centers, ContDiff ℝ ∞ (ψ x) ∧ HasCompactSupport (ψ x) ∧
            tsupport (ψ x) ⊆ Metric.ball x (P.scale x / 20) ∧
            (∀ y, ψ x y ∈ Icc (0 : ℝ) 1) ∧
            ∀ (j : ℕ) (y : Point d),
              P.scale x ^ j * ‖iteratedFDeriv ℝ j (ψ x) y‖ ≤ J j) ∧
          (∀ x ∈ P.centers, ∀ y ∈ P.centers,
            (Metric.ball x (P.scale x / 5) ∩ Metric.ball y (P.scale y / 5)).Nonempty →
            P.scale x ≤ 2 * P.scale y) ∧
          (∀ z, (P.centers.filter fun x => z ∈ Metric.ball x (P.scale x / 5)).card ≤ B) ∧
          MeasurableSet (dioCollar Ω P.centers P.scale P.tangentPoint) ∧
          volume (dioCollar Ω P.centers P.scale P.tangentPoint) ≤
            ENNReal.ofReal (V * h * (1 + |Real.log h|)) ∧
          (∑ x ∈ P.centers, min 1 (P.scale x ^ 2 / ε) ^ 2 * P.scale x ^ (d - 1)) ≤
            W * ε ^ (min 1 ((d - 1 : ℕ) / (2 : ℝ)) - 3 * δ)

end BoundaryLayers
