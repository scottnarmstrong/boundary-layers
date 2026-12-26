/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.BoundaryNorms

/-! Geometric carriers for the fixed-scale theory in PROOF §§1–6. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- The translated dilation of the open set of the reference domain. PROOF §1. -/
def dilatedDomain (Ω : Domain d) (s : ℝ) (z : Point d) : Set (Point d) :=
  (fun x => s • x + z) '' Ω.interior

/-- Membership in the fixed-scale family, with the outward normal specified on the frontier.
Only the boundary values of the supplied normal are used. PROOF §1. -/
def InDomainClass (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d) : Prop :=
  (∃ s : ℝ, 1 ≤ s ∧ ∃ z : Point d, D = dilatedDomain Ω s z ∧
    EqOn n (fun x => Ω.normal (s⁻¹ • (x - z))) (frontier D)) ∨
  (∃ ν : Point d, ‖ν‖ = 1 ∧ ∃ a : ℝ, D = halfSpace ν a ∧
    EqOn n (fun _ => ν) (frontier D)) ∨ D = univ

/-- A boundary graph in the inward coordinate, with a Euclidean parametrization of its
tangent plane. Used with one chart radius and one sequence of bounds on the class. PROOF §1.1. -/
def BoundaryGraph (D : Set (Point d)) (p ν : Point d) (ρ : ℝ)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ) : Prop :=
  ‖ν‖ = 1 ∧ LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0} ∧
  ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
  (∀ z ∈ Metric.ball 0 ρ, |h z| < ρ / 2) ∧
  ∀ z ∈ Metric.ball 0 ρ, ∀ t ∈ Set.Ioo (-ρ) ρ, p + E z - t • ν ∈ D ↔ h z < t

/-- The same Hausdorff normalization as `surface`, for a member of the domain class.
PROOF §§1.1, 3 and 6. -/
def domainSurface (D : Set (Point d)) : Measure (Point d) :=
  (Measure.euclideanHausdorffMeasure (d - 1)).restrict (frontier D)

/-- The inward normal parametrization. PROOF §§1.1, 5.1 and 6.4. -/
def collarPoint (n : Point d → Point d) (y : Point d) (t : ℝ) : Point d := y - t • n y

/-- An open collar strip, empty in the whole-space case. PROOF §§1.1 and 2.1. -/
def boundaryStrip (D : Set (Point d)) (h : ℝ) : Set (Point d) :=
  {x ∈ D | Metric.infEDist x (frontier D) < ENNReal.ofReal h}

/-- Smoothness on the closure side of an open ball patch. A strictly smaller ball
gives a compact set on the closure side. PROOF §§1.3, 2.2–2.3 and 6.3. -/
def SmoothPatch {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Set (Point d)) (p : Point d) (r : ℝ) (u : Point d → F) : Prop :=
  SmoothNear (closure D ∩ Metric.ball p r) u

/-- Pointwise bounds on derivatives in coordinates dilated by `r`. PROOF §§1.3 and 5.3. -/
def ScaledDerivBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (r : ℝ) (S : Set (Point d)) (M : ℝ) (u : Point d → F) : Prop :=
  ∀ j ≤ k, ∀ x ∈ S, r ^ j * ‖iteratedFDeriv ℝ j u x‖ ≤ M

end BoundaryLayers
