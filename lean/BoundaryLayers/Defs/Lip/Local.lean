/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Patch conventions for the large-scale estimates of PROOF §§2–3. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The ball intersected with the physical domain. PROOF §§2–3. -/
def lipCap (D : Set (Point d)) (p : Point d) (r : ℝ) : Set (Point d) :=
  D ∩ Metric.ball p r

/-- Local scale range. For flat domains there is no upper bound. PROOF §§2.2–3.3. -/
def LipRadius (D : Set (Point d)) (r : ℝ) : Prop :=
  0 < r ∧ (r ≤ 1 ∨ D = univ ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a)

/-- A patch with constant source and homogeneous physical data. There is no condition
on the spherical edge. PROOF §§2.2–2.3 and 3.3. -/
def ConstantPatch (bc : BoundaryCondition) (D : Set (Point d)) (n : Point d → Point d)
    (p : Point d) (r : ℝ) (A : Coeff d m) (f : Value m) (u : Field d m) : Prop :=
  SmoothNear (closure (lipCap D p r)) u ∧
    EqOn (ellipticOp A u) (fun _ => f) (lipCap D p r) ∧
    HasBoundaryCondition bc (frontier D ∩ Metric.ball p r) n A u 0

/-- A boundary center or a full interior ball handled as a conormal patch of full space.
PROOF §§2.2–2.3. -/
def LipCenter (bc : BoundaryCondition) (D : Set (Point d)) (p : Point d) (r : ℝ) : Prop :=
  p ∈ frontier D ∨ (bc = .conormal ∧ Metric.ball p r ⊆ D)

/-- Subtracting a constant is allowed for natural data and for full interior balls.
PROOF §§2.2–2.3. -/
def LipShift (bc : BoundaryCondition) (D : Set (Point d)) (p : Point d) (r : ℝ)
    (c : Value m) : Prop :=
  bc = .dirichlet → ¬ Metric.ball p r ⊆ D → c = 0

/-- The derivative and intercept constraints for the affine fit. In an interior ball
there is no constraint. PROOF §2.3. -/
def LipAffine (bc : BoundaryCondition) (D : Set (Point d)) (n : Point d → Point d)
    (H : Tensor d m) (p : Point d) (c : Value m) (B : Point d →L[ℝ] Value m) : Prop :=
  p ∈ frontier D →
    match bc with
    | .dirichlet => c = 0 ∧ ∃ b : Value m, ∀ x, B x = inner ℝ x (n p) • b
    | .conormal => conormal (fun _ => H) (n p) (fun x => B x) p = 0

/-- Excess of a specified affine fit. The scale range supplies a positive radius and
finite, positive cap volume. PROOF §2.3. -/
def lipExcess (D : Set (Point d)) (p : Point d) (r : ℝ) (u : Field d m)
    (c : Value m) (B : Point d →L[ℝ] Value m) : ℝ :=
  r ^ (-1 - (d : ℝ) / 2) *
    normLp 2 (volume.restrict (lipCap D p r)) (fun x => u x - (c + B (x - p)))

/-- The prescribed curvature error is zero on flat domains and on full interior
balls, and is bounded by the radius otherwise. PROOF §2.3. -/
def lipCurvature (D : Set (Point d)) (p : Point d) (r : ℝ) : ℝ :=
  open Classical in
  if Metric.ball p r ⊆ D ∨ ∃ ν a, ‖ν‖ = 1 ∧ D = halfSpace ν a then 0 else r

end BoundaryLayers
