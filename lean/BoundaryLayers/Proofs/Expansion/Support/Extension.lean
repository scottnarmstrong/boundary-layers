/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Choices
public import BoundaryLayers.Proofs.Expansion.Admissible.Extend
import all BoundaryLayers.Proofs.Expansion.Admissible.Extend
import BoundaryLayers.Proofs.Expansion.Admissible.Basic
import BoundaryLayers.Proofs.Expansion.Choices.Partition

/-! Extension of an admissible family to higher orders. The given bounds for the weights are replaced by
their maximum with a sequence which depends only on the domain. Expansion paper, Proposition 2.2. -/

open Set Filter Metric
open scoped ContDiff Topology

namespace BoundaryLayers

open BoundaryLayers.Admissible

/-- Extension to every higher order with a constant which does not depend on the
bounds `Hs`: the induction of Proposition 2.2 with the step of `Admissible/Extend.lean`. -/
public theorem Expansion.Extension.proof : Expansion.Extension.Stmt := by
  intro d Ω col hd
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_normal col
  obtain ⟨HP, HsP, hpart⟩ := Expansion.BoundaryPartition.proof Ω col hd
  refine ⟨HsP, fun J B hJB H => ?_⟩
  -- larger bounds
  have mono : ∀ {q : ℝ} {K σ : ℕ} {H₀ : ℝ} {Hs Hs' : ℕ → ℝ} {P : Patches d}, (∀ i, Hs i ≤ Hs' i) →
      Admissible col q K H₀ Hs σ P → Admissible col q K H₀ Hs' σ P := fun h hP =>
    { hP with weight_bound := fun α i p hp => (hP.weight_bound α i p hp).trans (h i) }
  induction B, hJB using Nat.le_induction with
  | base =>
    exact ⟨H, fun q _ Hs σ P hP => ⟨P, mono (fun i => le_max_left _ _) hP,
      Function.Embedding.refl _, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun β _ => ⟨β, rfl⟩⟩⟩
  | succ B hJB ih =>
    obtain ⟨H₁, ih⟩ := ih
    refine ⟨max (max H₁ HP) (max (H₁ + 9 * L) 1), fun q hq Hs σ P hP => ?_⟩
    obtain ⟨P₁, hP₁, hE₁⟩ := ih q hq Hs σ P hP
    have hq2 : q ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hq.1 2, pow_le_one₀ hq.1.le hq.2⟩
    obtain ⟨N, φ, hpos, hsum, hdiam, hover, hsmooth, hbound⟩ := hpart _ hq2
    have hH₁ : 0 < H₁ := by
      obtain ⟨x, hx⟩ : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
      have h3 := hP₁.partition 0 (Nat.zero_le _) x hx
      obtain ⟨γ, hγ, hγ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h3.trans_ne one_ne_zero)
      have h4 : 0 < Set.ncard {β | P₁.birth β = 0 ∧ x ∈ P₁.support Ω β} :=
        (Set.ncard_pos (Set.toFinite _)).2
          ⟨γ, (Finset.mem_filter.1 hγ).2, subset_closure ⟨hx, hγ0⟩⟩
      exact (Nat.cast_pos.2 h4).trans_le (hP₁.overlap 0 (Nat.zero_le _) x)
    obtain ⟨P₂, hP₂, hE₂, -⟩ := step (H' := max (max H₁ HP) (max (H₁ + 9 * L) 1)) hq.1 hP₁ hH₁
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_of_le_right (le_max_left _ _)) hL hlip φ hpos hsum hdiam hover hsmooth hbound
    exact ⟨P₂, mono (fun i => by rw [max_assoc, max_self]) hP₂, extends_trans hJB hE₁ hE₂⟩

end BoundaryLayers
