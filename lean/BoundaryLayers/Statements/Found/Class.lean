/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Geometry

/-! The reference domain, its dilates and the flat models. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§1.1 and 7. The flat estimates can use the Euclidean unit ball as
their fixed reference domain, chosen using the dimension alone. -/
def UnitBallDomain.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ Ω : Domain d, Ω.interior = Metric.ball 0 1

/-- PROOF §§1.1, 2.1–2.3 and 3.1. The class consists of nonempty open convex sets.
Every boundary point has a unit supporting normal. The class is closed under expansion
and translation. -/
def DomainClassBasic.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d), 2 ≤ d →
    InDomainClass Ω D n → IsOpen D ∧ D.Nonempty ∧ Convex ℝ D ∧
    (D ≠ univ → (frontier D).Nonempty) ∧
    (∀ p ∈ frontier D, ‖n p‖ = 1 ∧ D ⊆ halfSpace (n p) (inner ℝ p (n p))) ∧
    ∀ (s : ℝ) (z : Point d), 1 ≤ s →
      InDomainClass Ω ((fun x => s • x + z) '' D) (fun x => n (s⁻¹ • (x - z)))

/-- PROOF §§1.1, 1.3, 2.3 and 6.3. The chart size and derivative bounds depend only
on the reference domain and dimension. The inward height has zero first jet. -/
def DomainClassCharts.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
    ∃ (ρ : ℝ) (M : ℕ → ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ (∀ j, 0 ≤ M j) ∧
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ p ∈ frontier D,
        ∃ (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ),
          BoundaryGraph D p (n p) ρ E h ∧
          ∀ j : ℕ, ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ j h z‖ ≤ M j

/-- PROOF §6.3. The open domain belongs to the tangent half-space, and its closure
belongs to the closed supporting half-space. -/
def InwardHalfSpace.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ p ∈ boundary Ω,
    ‖Ω.normal p‖ = 1 ∧
    Ω.interior ⊆ halfSpace (Ω.normal p) (inner ℝ p (Ω.normal p)) ∧
    closure Ω.interior ⊆ {x | inner ℝ x (Ω.normal p) ≤ inner ℝ p (Ω.normal p)}

/-- PROOF §§2.2–2.3, 3.1 and 3.3. Cap volume has the Euclidean power at bounded radii
uniformly on the class, and at all radii for the flat models. Constants depend on Ω and d. -/
def DomainCapVolume.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
    ∃ c > 0, ∃ C > 0, ∀ (D : Set (Point d)) (n : Point d → Point d),
      InDomainClass Ω D n → ∀ p ∈ closure D, ∀ r : ℝ, 0 < r →
      (r ≤ 2 ∨ D = univ ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a) →
      ENNReal.ofReal (c * r ^ d) ≤ volume (D ∩ Metric.ball p r) ∧
      volume (D ∩ Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ d)

end BoundaryLayers
