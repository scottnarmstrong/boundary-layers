/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Group.ForwardDiff

/-! Finite-dimensional energy graphs, families with bounds that are powers of one large number, and functions with
one conical point. -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

section Graphs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The matrix of an evolution of pairs (potential, flux) with norm at most `K`, along which the energy
`Re ⟨u, h⟩` decreases at least at the rate `c (|u|² + |h|²)`. -/
def GraphDissipative (c K : ℝ) (M : U × U →L[ℂ] U × U) : Prop :=
  ‖M‖ ≤ K ∧ ∀ z : U × U, (inner ℂ (M z).1 z.2).re + (inner ℂ z.1 (M z).2).re ≤
    -(c * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))

/-- The generator which `M` induces on the graph of `X`, in the coordinate `u`. -/
def graphGenerator (M : U × U →L[ℂ] U × U) (X : U →L[ℂ] U) : U →L[ℂ] U :=
  (ContinuousLinearMap.fst ℂ U U).comp (M.comp ((ContinuousLinearMap.id ℂ U).prod X))

/-- The graph of `X` is invariant under `M`. -/
def GraphInvariant (M : U × U →L[ℂ] U × U) (X : U →L[ℂ] U) : Prop :=
  ∀ u, (M (u, X u)).2 = X (M (u, X u)).1

end Graphs

section Families

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function which is smooth on the open set `S`, with its derivative of order `j` bounded by `K ^ e j`. -/
def PowerBound (S : Set E) (K : ℝ) (e : ℕ → ℕ) (f : E → F) : Prop :=
  ContDiffOn ℝ ∞ f S ∧ ∀ j, ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ K ^ e j

end Families

section Cones

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Radius and direction off the center; the direction ranges over a neighborhood of the unit sphere. -/
def polarDomain (E : Type*) [NormedAddCommGroup E] : Set (ℝ × E) :=
  Ioi 0 ×ˢ {θ | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}

/-- The function `r B(r, ω)` in polar coordinates with center `a`. It vanishes at `a`. -/
def cone (a : E) (B : ℝ × E → V) (x : E) : V :=
  ‖x - a‖ • B (‖x - a‖, ‖x - a‖⁻¹ • (x - a))

/-- A profile which is smooth off the center, with bounded derivatives of every order up to the center, and zero for
radii at least one. Bounded derivatives for `r > 0` mean that the profile is smooth up to `r = 0`. -/
def ConeProfile (b : ℕ → ℝ) (B : ℝ × E → V) : Prop :=
  ContDiffOn ℝ ∞ B (polarDomain E) ∧
  (∀ j, ∀ z ∈ polarDomain E, ‖iteratedFDeriv ℝ j B z‖ ≤ b j) ∧
  ∀ z ∈ polarDomain E, 1 ≤ z.1 → B z = 0

end Cones

end BoundaryLayers
