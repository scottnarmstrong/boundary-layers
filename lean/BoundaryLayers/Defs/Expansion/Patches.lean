/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Domain

/-! Pieces of the boundary and their frozen normals. Expansion paper, Definition 2.1. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Finitely many patches, each with the order `birth` at which it enters, a weight on the boundary,
a frozen reference normal and a depth scale `T`. -/
structure Patches (d : ℕ) where
  card : ℕ
  birth : Fin card → ℕ
  weight : Fin card → Point d → ℝ
  ref : Fin card → Point d
  scale : Fin card → ℝ

/-- Closed support of a weight on the boundary. -/
def Patches.support (Ω : SmoothDomain d) (P : Patches d) (α : Fin P.card) : Set (Point d) :=
  closure {p ∈ Ω.boundary | P.weight α p ≠ 0}

/-- The conditions on the choice at `q = ε^(1/4)`, with bounds `H`, `Hs` and gap exponent `σ`. -/
structure Admissible {Ω : SmoothDomain d} (col : Collar Ω) (q : ℝ) (J : ℕ)
    (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ) (P : Patches d) : Prop where
  birth_le : ∀ α, P.birth α ≤ J
  partition : ∀ l ≤ J, ∀ p ∈ Ω.boundary, ∑ α with P.birth α = l, P.weight α p = 1
  overlap : ∀ l ≤ J, ∀ p,
    (Set.ncard {α | P.birth α = l ∧ p ∈ P.support Ω α} : ℝ) ≤ H
  ref_unit : ∀ α, ‖P.ref α‖ = 1
  scale_mem : ∀ α, 1 ≤ P.scale α ∧ P.scale α ≤ q⁻¹
  ref_close : ∀ α, ∀ p ∈ P.support Ω α, ‖Ω.normal p - P.ref α‖ ≤ H * q / P.scale α
  weight_smooth : ∀ α, ContDiffOn ℝ ∞ (P.weight α ∘ col.foot) col.region
  weight_bound : ∀ α (i : ℕ), ∀ p ∈ col.region,
    (q ^ 3 * P.scale α) ^ i * ‖iteratedFDeriv ℝ i (P.weight α ∘ col.foot) p‖ ≤ Hs i
  gap : ∀ α (k : Fin d → ℤ), project (P.ref α) (lattice k) ≠ 0 →
    (H * P.scale α * ‖lattice k‖ ^ σ)⁻¹ ≤ ‖project (P.ref α) (lattice k)‖
  later_shorter : ∀ α β, P.birth α < P.birth β →
    (∃ p ∈ P.support Ω α, ∃ p' ∈ P.support Ω β, Dist.dist p p' ≤ q ^ 2) →
    P.scale β ≤ H * P.scale α

/-- The patches of `P'` which are born at most at the order `J` are, up to renumbering, exactly the patches of `P`. -/
def Extends (J : ℕ) (P P' : Patches d) : Prop :=
  ∃ e : Fin P.card ↪ Fin P'.card, (∀ α, P'.birth (e α) = P.birth α ∧ P'.weight (e α) = P.weight α ∧
    P'.ref (e α) = P.ref α ∧ P'.scale (e α) = P.scale α) ∧ ∀ β, P'.birth β ≤ J → β ∈ Set.range e

/-- An admissible family for which only the bounds `Hs i`, `i ≤ k`, on the derivatives of the weights are used. -/
def AdmissibleTo {Ω : SmoothDomain d} (col : Collar Ω) (q : ℝ) (J k : ℕ) (H : ℝ) (Hs : ℕ → ℝ) (σ : ℕ)
    (P : Patches d) : Prop :=
  ∃ Hs' : ℕ → ℝ, (∀ i ≤ k, Hs' i ≤ Hs i) ∧ Admissible col q J H Hs' σ P

end BoundaryLayers
