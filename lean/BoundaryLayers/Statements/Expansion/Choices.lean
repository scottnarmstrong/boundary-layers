/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates

/-! Rational directions and partitions of the boundary. Expansion paper, Section 3. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- Near every direction there is a rational one whose lattice projections are not small. Expansion paper,
Lemma 3.1. -/
def Expansion.Rounding.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C > 0, ∃ q₀ > 0, ∀ n₀ : Point d, ‖n₀‖ = 1 → ∀ q ∈ Ioc (0 : ℝ) q₀,
    ∃ (T : ℝ) (k : Fin d → ℤ), 1 ≤ T ∧ T ≤ q⁻¹ ∧ k ≠ 0 ∧ ‖lattice k‖ ≤ 2 * (q ^ 2)⁻¹ ∧
      let ν := ‖lattice k‖⁻¹ • lattice k
      ‖n₀ - ν‖ ≤ C * q / T ∧
      ∀ k' : Fin d → ℤ, project ν (lattice k') ≠ 0 → (2 * T * ‖lattice k'‖)⁻¹ ≤ ‖project ν (lattice k')‖

/-- Partitions of unity on the boundary at every small length `s`, with bounded overlap. Expansion paper, proof of
Proposition 2.2. -/
def Expansion.BoundaryPartition.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d) (col : Collar Ω), 2 ≤ d →
  ∃ (H : ℝ) (Hs : ℕ → ℝ), ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (N : ℕ) (φ : Fin N → Point d → ℝ),
    (∀ a p, 0 ≤ φ a p) ∧
    (∀ p ∈ Ω.boundary, ∑ a, φ a p = 1) ∧
    (∀ a, ∃ p ∈ Ω.boundary, φ a p ≠ 0 ∧ ∀ p' ∈ Ω.boundary, φ a p' ≠ 0 → Dist.dist p p' ≤ 4 * s) ∧
    (∀ p, (Set.ncard {a | p ∈ closure {p' ∈ Ω.boundary | φ a p' ≠ 0}} : ℝ) ≤ H) ∧
    (∀ a, ContDiffOn ℝ ∞ (φ a ∘ col.foot) col.region) ∧
    ∀ a (i : ℕ), ∀ p ∈ col.region, s ^ i * ‖iteratedFDeriv ℝ i (φ a ∘ col.foot) p‖ ≤ Hs i

/-- Every admissible family can be extended to higher orders. The given bounds `Hs` of the weights are replaced by their
maximum with a sequence `Cs` which depends only on the domain, and the new constant `H'` does not depend on `Hs`.
Expansion paper, Proposition 2.2. -/
def Expansion.Extension.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : SmoothDomain d) (col : Collar Ω), 2 ≤ d →
  ∃ Cs : ℕ → ℝ, ∀ (J B : ℕ), J ≤ B → ∀ H : ℝ, ∃ H' : ℝ,
  ∀ q ∈ Ioc (0 : ℝ) 1, ∀ (Hs : ℕ → ℝ) (σ : ℕ) (P : Patches d), Admissible col q J H Hs σ P →
    ∃ P', Admissible col q B H' (fun i => max (Hs i) (Cs i)) σ P' ∧ Extends J P P'

end BoundaryLayers
