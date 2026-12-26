/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Dio.Cover
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Moments of the ball sizes and the two rate estimates that use them. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- Size moments through the endpoint. Constants depend on dimension, the tail constant
and the subcritical order. Used for the collar and squared weight in PROOF §6.4. -/
def DioSizeMoments.Stmt : Prop :=
  2 ≤ d → ∀ A : ℝ, 0 < A →
    (∀ q : ℝ, 0 ≤ q → q < (d - 1 : ℕ) → ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (Point d)) (a : Point d → ℝ) (h : ℝ),
        0 < h → h ≤ 1 → (∀ x ∈ S, 0 < a x) → DioSizeTail S a h A →
        (∑ x ∈ S, a x ^ ((d - 1 : ℕ) + q : ℝ)) ≤ C * h ^ q) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Point d)) (a : Point d → ℝ) (h : ℝ),
      0 < h → h ≤ 1 → (∀ x ∈ S, 0 < a x) → DioSizeTail S a h A →
      (∑ x ∈ S, a x ^ (2 * (d - 1))) ≤ C * h ^ (d - 1) * (1 + |Real.log h|))

/-- The volume of the padded region in PROOF §6.4. The constant depends only
on dimension and the size tail bound. -/
def DioCollarVolume.Stmt : Prop :=
  2 ≤ d → ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Domain d) (S : Finset (Point d)) (a : Point d → ℝ)
      (p : Point d → Point d) (h : ℝ),
      0 < h → h ≤ 1 → (∀ x ∈ S, 0 < a x) → DioSizeTail S a h A →
      MeasurableSet (dioCollar Ω S a p) ∧
      volume (dioCollar Ω S a p) ≤ ENNReal.ofReal (C * h * (1 + |Real.log h|))

/-- The capped squared weight of PROOF §6.4. The constant depends on dimension,
the tail bound and `δ`. The endpoint logarithm is absorbed into the displayed power. -/
def DioSquaredWeight.Stmt : Prop :=
  2 ≤ d → ∀ (A δ : ℝ), 0 < A → 0 < δ → δ < 1 / 4 →
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Point d)) (a : Point d → ℝ) (ε : ℝ),
      0 < ε → ε ≤ 1 → (∀ x ∈ S, 0 < a x) → DioSizeTail S a (ε ^ (1 - δ)) A →
      (∑ x ∈ S, min 1 (a x ^ 2 / ε) ^ 2 * a x ^ (d - 1)) ≤
        C * ε ^ (min 1 ((d - 1 : ℕ) / (2 : ℝ)) - 3 * δ)

end BoundaryLayers
