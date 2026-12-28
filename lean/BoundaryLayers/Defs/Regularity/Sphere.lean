/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Geometry
public import BoundaryLayers.Defs.Regularity.Abstract
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Functions on the unit sphere with conical points at the rational directions. Functions on the sphere are written as
functions on the ambient space, and smoothness means smoothness in a neighborhood of the sphere. -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integer vectors without a common factor. Each rational direction has exactly one such vector. -/
def PrimitiveVector {d : ℕ} (k : Fin d → ℤ) : Prop := k ≠ 0 ∧ Finset.univ.gcd k = 1

/-- The unit vector in the direction of an integer vector. Its height is `‖lattice k‖`. -/
def direction {d : ℕ} (k : Fin d → ℤ) : Point d := ‖lattice k‖⁻¹ • lattice k

/-- Orthonormal coordinates in the hyperplane orthogonal to each rational direction. -/
def IsFrame (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) : Prop :=
  ∀ k y, inner ℝ (direction k) (e k y) = 0

/-- The point of the unit sphere above `y`, seen from the direction `ν`. -/
def capPoint (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (y : Point D) : Point (D + 1) :=
  √(1 - ‖y‖ ^ 2) • ν + e y

/-- The cone with profile `B` on the cap around `ν`, and zero on the opposite half of the sphere. -/
def capCone (ν : Point (D + 1)) (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (B : ℝ × Point D → V) (n : Point (D + 1)) : V :=
  open Classical in
  if 0 < inner ℝ ν n then cone 0 B (ContinuousLinearMap.adjoint e.toContinuousLinearMap n) else 0

/-- The open shell around the unit sphere. -/
def shell (d : ℕ) : Set (Point d) := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}

/-- A function on the sphere, extended constantly along rays, which is smooth in polar coordinates near the rational
directions of height at most `K` and smooth away from them, with bounds which are powers of `K`. -/
structure PoleBound (K : ℝ) (b : ℕ) (p : ℕ → ℕ) (q : ℕ → ℕ → ℕ)
    (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)) (F : Point (D + 1) → V) : Prop where
  homogeneous : ∀ x, x ≠ 0 → F x = F (‖x‖⁻¹ • x)
  polar : ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ K →
    PowerBound (Ioo 0 (K ^ b)⁻¹ ×ˢ {θ : Point D | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}) K p
      (fun z => F (capPoint (direction k) (e k) (z.1 • z.2)))
  center : ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ K → ∀ y, ‖y‖ < (K ^ b)⁻¹ →
    ‖F (capPoint (direction k) (e k) y) - F (direction k)‖ ≤ K ^ p 0 * ‖y‖
  ordinary : ∀ a, PowerBound {x | x ∈ shell (D + 1) ∧ ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ K →
    (K ^ a)⁻¹ < ‖‖x‖⁻¹ • x - direction k‖} K (q a) F

end BoundaryLayers
