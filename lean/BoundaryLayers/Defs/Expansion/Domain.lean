/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Geometry

/-! Smooth bounded domains without convexity, and normal coordinates near the boundary. Expansion paper, Section 2.1. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- A nonempty bounded open set with smooth boundary, outward unit normal `normal`. No convexity,
no connectedness, no condition on flat parts of the boundary. -/
structure SmoothDomain (d : ℕ) where
  interior : Set (Point d)
  nonempty : interior.Nonempty
  bounded : Bornology.IsBounded interior
  normal : Point d → Point d
  definingFunction : ∃ ρ : Point d → ℝ, ContDiff ℝ ∞ ρ ∧ interior = {x | ρ x < 0} ∧
    ∀ x ∈ frontier interior, ρ x = 0 ∧ ‖normal x‖ = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ ρ x v = c * inner ℝ (normal x) v

def SmoothDomain.boundary (Ω : SmoothDomain d) : Set (Point d) := frontier Ω.interior

/-- Distance to the boundary. -/
def SmoothDomain.dist (Ω : SmoothDomain d) (x : Point d) : ℝ := Metric.infDist x Ω.boundary

/-- Normal coordinates `x = foot x - depth x • n (foot x)` at distance less than `2 * radius` from the boundary, on both
sides, with fixed cutoffs. `radius` is `r₀` in the paper. -/
structure Collar (Ω : SmoothDomain d) where
  radius : ℝ
  radius_pos : 0 < radius
  foot : Point d → Point d
  depth : Point d → ℝ
  smooth : ContDiffOn ℝ ∞ foot (Metric.thickening (2 * radius) Ω.boundary) ∧
    ContDiffOn ℝ ∞ depth (Metric.thickening (2 * radius) Ω.boundary)
  coordinates : ∀ x ∈ Metric.thickening (2 * radius) Ω.boundary,
    foot x ∈ Ω.boundary ∧ |depth x| < 2 * radius ∧
      x = foot x - depth x • Ω.normal (foot x) ∧ (x ∈ Ω.interior ↔ 0 < depth x)
  inverse : ∀ p ∈ Ω.boundary, ∀ s : ℝ, |s| < 2 * radius →
    foot (p - s • Ω.normal p) = p ∧ depth (p - s • Ω.normal p) = s
  /-- cutoff in the physical depth `δ` -/
  ζ : ℝ → ℝ
  /-- wider cutoff in the physical depth, equal to one near the support of `ζ` -/
  κ : ℝ → ℝ
  /-- cutoff in the scaled depth `δ/ε` -/
  η : ℝ → ℝ
  smooth_cutoffs : ContDiff ℝ ∞ ζ ∧ ContDiff ℝ ∞ κ ∧ ContDiff ℝ ∞ η
  ζ_spec : (∀ s, |s| ≤ radius / 4 → ζ s = 1) ∧ ∀ s, radius / 2 ≤ |s| → ζ s = 0
  κ_spec : (∀ s, |s| ≤ 5 * radius / 8 → κ s = 1) ∧ ∀ s, 7 * radius / 8 ≤ |s| → κ s = 0
  η_spec : (∀ t, t ≤ 1 → η t = 1) ∧ ∀ t, 2 ≤ t → η t = 0

/-- The open set in which the slow variable `p` of the layers varies. -/
def Collar.region {Ω : SmoothDomain d} (col : Collar Ω) : Set (Point d) :=
  Metric.thickening col.radius Ω.boundary

end BoundaryLayers
