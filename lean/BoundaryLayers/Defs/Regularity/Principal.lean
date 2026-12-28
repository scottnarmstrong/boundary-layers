/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import BoundaryLayers.Defs.Regularity.Spaces

/-! The derivatives of the first critical order of a series of cones, as distributions. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of order `D + 1` of the function `F` on `ℝ ^ D` are the sum of the function `G` in weak
`L^{D / (D - 1)}`, of the point masses `w i` at the points `a i`, and of the principal values of the functions
`r ^ (-D) Θ i (σ)`, where `r` and `σ` are the polar coordinates at the center `a i` and `Θ i` has mean zero on the unit
sphere. The number `N` bounds the norm of `G`, the sum of the masses, and the sum of the suprema of the `Θ i`. -/
structure PrincipalSeries {ι : Type} (N : ℝ) (a : ι → Point D) (G : Point D → Point D [×(D + 1)]→L[ℝ] V)
    (w : ι → Point D [×(D + 1)]→L[ℝ] V) (Θ : ι → Point D → Point D [×(D + 1)]→L[ℝ] V) (F : Point D → V) : Prop where
  locallyIntegrable : LocallyIntegrable G volume
  weak : ∀ t > 0, volume {x | t < ‖G x‖} ≤ ENNReal.ofReal ((N / t) ^ ((D : ℝ) / (D - 1)))
  masses : Summable fun i => ‖w i‖
  masses_le : ∑' i, ‖w i‖ ≤ N
  continuous : ∀ i, ContinuousOn (Θ i) (Metric.sphere 0 1)
  bound : ∃ S : ι → ℝ, Summable S ∧ ∑' i, S i ≤ N ∧ ∀ i σ, ‖σ‖ = 1 → ‖Θ i σ‖ ≤ S i
  mean_zero : ∀ i, ∫ σ, Θ i (σ : Metric.sphere (0 : Point D) 1) ∂(volume : Measure (Point D)).toSphere = 0
  pairing : ∀ φ : Point D → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Fin (D + 1) → Point D, ∃ p : ι → V,
    (Summable fun i => ‖p i‖) ∧
    (∀ i, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x - a i‖},
      φ x • (‖x - a i‖ ^ D)⁻¹ • Θ i (‖x - a i‖⁻¹ • (x - a i)) v) (𝓝[>] 0) (𝓝 (p i))) ∧
    (-1 : ℝ) ^ (D + 1) • ∫ x, iteratedFDeriv ℝ (D + 1) φ x v • F x =
      (∫ x, φ x • G x v) + (∑' i, φ (a i) • w i v) + ∑' i, p i

end BoundaryLayers
