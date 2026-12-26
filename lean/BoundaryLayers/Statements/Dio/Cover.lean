/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Dio.Cover

/-! The Lipschitz scale, ball selection and surface counting of PROOF §6.4. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- The infimum is a positive Lipschitz scale and has an approximate good minimizer.
Used by `DioBoundaryCover` in PROOF §6.4. -/
def DioScaleFacts.Stmt : Prop :=
  ∀ (Ω : Domain d) (good : Set (Point d)) (h : ℝ), 0 < h →
    (∃ z ∈ boundary Ω ∩ good, 0 < boundaryKappa Ω z) →
    let a := dioScale Ω good h
    LipschitzWith 1 a ∧ (∀ x, h ≤ a x) ∧
    (∀ z ∈ boundary Ω ∩ good, 0 < boundaryKappa Ω z → a z ≤ h / boundaryKappa Ω z) ∧
    ∀ x, ∃ z ∈ boundary Ω ∩ good,
      dist x z ≤ 2 * a x ∧ h ≤ 2 * a x * boundaryKappa Ω z

/-- Finite balls from the open-ball Vitali lemma and compactness. Used by
`DioBoundaryCover` in PROOF §6.4. -/
def DioBallSelect.Stmt : Prop :=
  ∀ (S : Set (Point d)) (a : Point d → ℝ) (h M : ℝ),
    IsCompact S → 0 < h → (∀ x ∈ S, h ≤ a x ∧ a x ≤ M) →
    ∃ P : Finset (Point d), (P : Set (Point d)) ⊆ S ∧
      (P : Set (Point d)).PairwiseDisjoint (fun x => Metric.ball x (a x / 100)) ∧
      S ⊆ ⋃ x ∈ (P : Set (Point d)), Metric.ball x (a x / 25)

open Classical in
/-- Neighbour comparability and multiplicity at the scale of projected collars.
The overlap bound depends only on dimension. Used by PROOF §6.4 and `DioPartition`. -/
def DioBallOverlap.Stmt : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ (S : Finset (Point d)) (a : Point d → ℝ),
    LipschitzWith 1 a → (∀ x ∈ S, 0 < a x) →
    (S : Set (Point d)).PairwiseDisjoint (fun x => Metric.ball x (a x / 100)) →
    (∀ x ∈ S, ∀ y ∈ S,
      (Metric.ball x (a x / 5) ∩ Metric.ball y (a y / 5)).Nonempty → a x ≤ 2 * a y) ∧
    ∀ z : Point d, (S.filter fun x => z ∈ Metric.ball x (a x / 5)).card ≤ B

/-- The cover and surface size tail of PROOF §6.4. The constant depends only on the
fixed domain. The good points can be chosen in any prescribed full-measure set. -/
def DioBoundaryCover.Stmt : Prop :=
  2 ≤ d → ∀ Ω : Domain d, ∃ C : ℝ, 0 < C ∧
    ∀ good : Set (Point d), (∀ᵐ x ∂surface Ω, x ∈ good) →
    ∀ h : ℝ, 0 < h → h ≤ 1 → Nonempty (DioCoverData Ω good h C)

end BoundaryLayers
