/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! Geometry, measures and periodic coordinates. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ} {ι : Type*}

/-- Finite real coordinate vectors with the Euclidean norm. AKMP, Section 1.2. -/
abbrev Vec (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
/-- Ambient Euclidean space of dimension d. AKMP, (1.2). -/
abbrev Point (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
/-- Euclidean space of m system components. SZ16, (1.2). -/
abbrev Value (m : ℕ) := Vec (Fin m)
/-- A vector-valued field on ambient space. SZ16, (1.2). -/
abbrev Field (d m : ℕ) := Point d → Value m
/-- Assemble real coordinates into a Euclidean vector. AKMP, Section 1.2. -/
def vec [Fintype ι] (f : ι → ℝ) : Vec ι := WithLp.toLp 2 f

/-- The unit coordinate vector in direction i. AKMP, Section 1.2. -/
def basis (i : Fin d) : Point d := EuclideanSpace.single i 1

/-- Smoothness on an open neighborhood of the given set, including its boundary when the set is closed. SZ16,
Section 9. -/
def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) : Prop :=
  ∃ U : Set E, IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) f U

/-- A nonempty bounded convex domain with a smooth defining function and an outward unit normal on its boundary.
The uniform quadratic supporting-plane inequality expresses positive curvature, the meaning of strict convexity
used here. AKMP, (1.2); SZ16, Theorem 1.1. -/
structure Domain (d : ℕ) where
  interior : Set (Point d)
  nonempty : interior.Nonempty
  bounded : Bornology.IsBounded interior
  convex : Convex ℝ interior
  normal : Point d → Point d
  smoothNormal : SmoothNear (frontier interior) normal
  definingFunction : ∃ ρ : Point d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ρ ∧ interior = {x | ρ x < 0} ∧
    ∀ x ∈ frontier interior, ρ x = 0 ∧ ‖normal x‖ = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ ρ x v = c * inner ℝ (normal x) v
  uniformConvexity : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ frontier interior, ∀ y ∈ closure interior,
    c * ‖x - y‖ ^ 2 ≤ inner ℝ (normal x) (x - y)

/-- The topological boundary of the domain. AKMP, (1.2). -/
def boundary (Ω : Domain d) : Set (Point d) := frontier Ω.interior

/-- Euclidean-normalized Hausdorff measure of dimension d − 1 restricted to the boundary. AKMP, Section 1.2. -/
def surface (Ω : Domain d) : Measure (Point d) :=
  (Measure.euclideanHausdorffMeasure (d - 1)).restrict (boundary Ω)

/-- Lebesgue measure restricted to the interior. AKMP, Theorem 1. -/
def bulk (Ω : Domain d) : Measure (Point d) := volume.restrict Ω.interior

/-- Orthogonal projection onto the tangent plane when n is a unit normal. SZ17, (2.8). -/
def project (n v : Point d) : Point d := v - inner ℝ n v • n

/-- The tangential vector n_i e_j − n_j e_i for the outward normal n. SZ16, (1.1). -/
def tangent (n : Point d) (i j : Fin d) : Point d :=
  n i • basis j - n j • basis i

/-- The open half-space on the inward side of the plane x ⋅ n = a, for outward unit normal n. SZ17, (1.14) uses
offset −a. This is the inward-side reading of AKMP, Section 1.2. -/
def halfSpace (n : Point d) (a : ℝ) : Set (Point d) := {x | inner ℝ x n < a}

/-- Embed integer coordinate vectors into Euclidean space. SZ17, (1.11). -/
def lattice (z : Fin d → ℤ) : Point d := vec fun i => (z i : ℝ)

/-- Period one in every coordinate. AKMP, (1.5). -/
def Periodic {F : Type*} (f : Point d → F) : Prop := ∀ y z, f (y + lattice z) = f y

/-- The half-open unit cube representing one period. SZ17, (1.2). -/
def cell (d : ℕ) : Set (Point d) := {y | ∀ i, y i ∈ Ico (0 : ℝ) 1}

/-- Torus integration realized as volume on the unit cube. SZ16, (1.7). -/
def torus (d : ℕ) : Measure (Point d) := volume.restrict (cell d)

/-- The integral over the unit cell, which has volume one. This formula requires integrability to represent a mean.
SZ16, (1.7). -/
def average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Point d → F) : F := ∫ y, f y ∂torus d

end BoundaryLayers
