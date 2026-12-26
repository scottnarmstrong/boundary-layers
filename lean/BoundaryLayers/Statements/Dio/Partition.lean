/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Dio.Cover
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Scale-controlled partition of unity on the covering balls. -/

@[expose] public section

open Set
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- The cutoff is one before normalization on the covering ball and supported after
normalization within radius `a/20`. Constants depend only on dimension and order.
Used in the boundary terms of PROOF §6.4. -/
def DioPartition.Stmt : Prop :=
  ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
    ∀ (S : Finset (Point d)) (a : Point d → ℝ),
      LipschitzWith 1 a → (∀ x ∈ S, 0 < a x) →
      (S : Set (Point d)).PairwiseDisjoint (fun x => Metric.ball x (a x / 100)) →
      ∃ ψ : Point d → Point d → ℝ,
        (∃ U : Set (Point d), IsOpen U ∧
          (⋃ x ∈ (S : Set (Point d)), Metric.ball x (a x / 25)) ⊆ U ∧
          ∀ y ∈ U, (∑ x ∈ S, ψ x y) = 1) ∧
        ∀ x ∈ S, ContDiff ℝ ∞ (ψ x) ∧ tsupport (ψ x) ⊆ Metric.ball x (a x / 20) ∧
          HasCompactSupport (ψ x) ∧ (∀ y, ψ x y ∈ Icc (0 : ℝ) 1) ∧
          ∀ (j : ℕ) (y : Point d), a x ^ j * ‖iteratedFDeriv ℝ j (ψ x) y‖ ≤ C j

end BoundaryLayers
