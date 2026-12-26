/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Dio.Kappa
public import BoundaryLayers.Defs.Main.Layers

/-! Arithmetic of unit normals and its distribution on the boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- SZ16 L2722–2737. Bounds, certificate and measurability used in PROOF §§6.4 and 7. -/
def DioKappaFacts.Stmt : Prop :=
  Measurable (dioKappa (d := d)) ∧
  (∀ n : Point d, 0 ≤ dioKappa n ∧ dioKappa n ≤ 1) ∧
  ∀ n : Point d, ‖n‖ = 1 →
    (0 < dioKappa n ↔ Diophantine n) ∧
    ∀ z : Fin d → ℤ, z ≠ 0 →
      dioKappa n * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖

/-- AKMP L501–524. A cap estimate of order `d-1` implies the arithmetic tail.
The constant depends only on dimension. Used for the boundary tail in PROOF §§6.4 and 7. -/
def DioTailFromCaps.Stmt : Prop :=
  2 ≤ d → ∃ C : ℝ, 0 < C ∧
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (ν : X → Point d) (A : ℝ),
    0 < A → (∀ᵐ x ∂μ, ‖ν x‖ = 1) →
    (∀ v : Point d, ‖v‖ = 1 → ∀ s : ℝ, 0 < s →
      μ (ν ⁻¹' Metric.ball v s) ≤ ENNReal.ofReal (A * s ^ (d - 1))) →
    ∀ t : ℝ, 0 < t →
      μ {x | dioKappa (ν x) < t} ≤ ENNReal.ofReal (C * A * t ^ (d - 1))

/-- AKMP L633–637 and SZ16 L2739–2746. Lower surface density for good-point
sampling and ball counting in PROOF §6.4. The constant depends on the fixed domain. -/
def DioSurfaceBallLower.Stmt : Prop :=
  2 ≤ d → ∀ Ω : Domain d, ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ boundary Ω, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * min r 1 ^ (d - 1)) ≤ surface Ω (Metric.ball x r)

/-- AKMP L510–527, SZ16 L2722–2737. The constant depends on the fixed domain.
Supplies almost-everywhere Diophantine normals to PROOF §§6.4 and 7. -/
def DioBoundaryTail.Stmt : Prop :=
  2 ≤ d → ∀ Ω : Domain d, Measurable (boundaryKappa Ω) ∧
    (∀ᵐ x ∂surface Ω, 0 < boundaryKappa Ω x ∧ Diophantine (Ω.normal x)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      surface Ω {x | boundaryKappa Ω x < t} ≤ ENNReal.ofReal (C * t ^ (d - 1))

/-- AKMP L495–512. Dimension-only tail and almost-everywhere positivity on the sphere.
Supplies the round-domain case of PROOF §6.4. -/
def DioSphereTail.Stmt : Prop :=
  2 ≤ d →
  let μ := (Measure.euclideanHausdorffMeasure (d - 1)).restrict
    (Metric.sphere (0 : Point d) 1)
  (∀ᵐ n ∂μ, 0 < dioKappa n) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      μ {n | dioKappa n < t} ≤ ENNReal.ofReal (C * t ^ (d - 1))

/-- The inverse moment used in PROOF §7.6. The constant depends on the fixed domain
and on `q`. SZ16 L2739–2746. -/
def DioInverseMoment.Stmt : Prop :=
  2 ≤ d → ∀ (Ω : Domain d) (q : ℝ), 0 < q → q < (d - 1 : ℕ) →
    ∃ C : ℝ, 0 < C ∧ Integrable (fun x => boundaryKappa Ω x ^ (-q)) (surface Ω) ∧
      (∫ x, boundaryKappa Ω x ^ (-q) ∂surface Ω) ≤ C

/-- The sampling step in PROOF §§6.4 and 7.6. The constant depends only on the
fixed domain. Every boundary ball of radius at most one contains an agreement
point with certificate at least proportional to the radius. -/
def DioGoodSample.Stmt : Prop :=
  2 ≤ d → ∀ Ω : Domain d, ∃ c : ℝ, 0 < c ∧
    ∀ good : Set (Point d), (∀ᵐ x ∂surface Ω, x ∈ good) →
    ∀ x ∈ boundary Ω, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ z ∈ boundary Ω ∩ good, dist x z < r ∧ c * r ≤ boundaryKappa Ω z

end BoundaryLayers
