/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Dio.Kappa
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Boundary-adapted balls with distinct quadrature centres and tangent points. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- The infimum of the price of reaching a point with a positive certificate. PROOF §6.4. -/
def dioScale (Ω : Domain d) (good : Set (Point d)) (h : ℝ) (x : Point d) : ℝ :=
  sInf ((fun z => h / boundaryKappa Ω z + dist x z) ''
    {z ∈ boundary Ω ∩ good | 0 < boundaryKappa Ω z})

/-- Boundary size tail, with the surface-dimensional mass of each centre. PROOF §6.4. -/
def DioSizeTail (S : Finset (Point d)) (a : Point d → ℝ) (h A : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    (∑ x ∈ S.filter (fun x => s ≤ a x), a x ^ (d - 1)) ≤ A * min 1 ((h / s) ^ (d - 1))

/-- The padded region excluded from the forcing. Here `p x` is the tangent point.
The bounded-overlap estimate is used on balls about `x`. PROOF §6.4. -/
def dioCollar (Ω : Domain d) (S : Finset (Point d)) (a : Point d → ℝ)
    (p : Point d → Point d) : Set (Point d) :=
  Ω.interior ∩ ⋃ x ∈ (S : Set (Point d)), Metric.ball (p x) (3 * a x)

/-- The data of the ball cover. The small balls are disjoint, the covering balls
have radii `a/25` and the footprint balls have radii `a/5`. PROOF §6.4. -/
structure DioCoverData (Ω : Domain d) (good : Set (Point d)) (h C : ℝ) where
  centers : Finset (Point d)
  scale : Point d → ℝ
  tangentPoint : Point d → Point d
  lipschitz : LipschitzWith 1 scale
  lower : ∀ x, h ≤ scale x
  upper : ∀ x ∈ boundary Ω, scale x ≤ C * Real.sqrt h
  center_mem : ∀ x ∈ centers, x ∈ boundary Ω
  disjoint : (centers : Set (Point d)).PairwiseDisjoint
    (fun x => Metric.ball x (scale x / 100))
  cover : boundary Ω ⊆ ⋃ x ∈ (centers : Set (Point d)), Metric.ball x (scale x / 25)
  witness : ∀ x ∈ centers, tangentPoint x ∈ boundary Ω ∩ good ∧
    dist x (tangentPoint x) ≤ 2 * scale x ∧
    h ≤ 2 * scale x * boundaryKappa Ω (tangentPoint x)
  tail : DioSizeTail centers scale h C

end BoundaryLayers
