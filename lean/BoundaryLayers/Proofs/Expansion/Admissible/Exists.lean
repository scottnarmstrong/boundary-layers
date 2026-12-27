/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Admissible.Extend
import BoundaryLayers.Proofs.Expansion.Choices.Partition
import BoundaryLayers.Proofs.Expansion.Choices.Rounding

/-! Admissible families exist: the order zero is chosen with the rational directions of Lemma 3.1,
and then it is extended. Expansion paper, Proposition 2.2. -/

open Set Filter Metric
open scoped ContDiff Topology

namespace BoundaryLayers

namespace Admissible

variable {d : ℕ} {Ω : SmoothDomain d}

/-- The order zero. -/
private theorem base (col : Collar Ω) (hd : 2 ≤ d) :
    ∃ (H : ℝ) (Hs : ℕ → ℝ) (q₀ : ℝ), 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → q ≤ 1 →
      ∃ P : Patches d, Admissible col q 0 H Hs 1 P ∧
        ∀ α, (∀ p, 0 ≤ P.weight α p) ∧ ∃ (k : Fin d → ℤ) (r : ℝ), P.ref α = r • lattice k := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_normal col
  obtain ⟨HP, HsP, hpart⟩ := Expansion.BoundaryPartition.proof Ω col hd
  obtain ⟨C, hC, q₀, hq₀, hround⟩ := Expansion.Rounding.proof d hd
  refine ⟨max HP (max (4 * L + C) 2), HsP, q₀, hq₀, fun q hq hqq hq1 => ?_⟩
  have hq2 : q ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ hq.le hq1⟩
  obtain ⟨N, φ, hpos, hsum, hdiam, hover, hsmooth, hbound⟩ := hpart _ hq2
  choose c hc hca hcd using hdiam
  choose T k hT1 hT2 hk _ hr using fun a =>
    hround (Ω.normal (c a)) (Collar.norm_normal_of_mem (hc a)) q ⟨hq, hqq⟩
  let ν : Fin N → Point d := fun a => ‖lattice (k a)‖⁻¹ • lattice (k a)
  have hν : ∀ a, ‖ν a‖ = 1 := fun a => by
    have h0 : lattice (k a) ≠ 0 := fun h => hk a <| by
      funext i
      have := congrArg (fun v : Point d => v i) h
      exact Int.cast_eq_zero.1 (show ((k a i : ℤ) : ℝ) = 0 from this)
    simp only [ν, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)
  let P : Patches d := { card := N, birth := fun _ => 0, weight := φ, ref := ν, scale := T }
  refine ⟨P, ?_, fun a => ⟨hpos a, k a, _, rfl⟩⟩
  constructor
  · exact fun _ => le_rfl
  · intro l hl p hp
    obtain rfl : l = 0 := by omega
    change ∑ a ∈ Finset.univ.filter (fun _ : Fin N => (0 : ℕ) = 0), φ a p = 1
    rw [Finset.filter_true_of_mem fun _ _ => rfl]
    exact hsum p hp
  · intro l hl p
    obtain rfl : l = 0 := by omega
    have e : {a | P.birth a = 0 ∧ p ∈ P.support Ω a} =
        {a : Fin N | p ∈ closure {p' ∈ Ω.boundary | φ a p' ≠ 0}} := by
      ext a
      exact and_iff_right rfl
    rw [e]
    exact (hover p).trans (le_max_left _ _)
  · exact hν
  · exact fun a => ⟨hT1 a, hT2 a⟩
  · intro a p hp
    change p ∈ closure {p ∈ Ω.boundary | φ a p ≠ 0} at hp
    change ‖Ω.normal p - ν a‖ ≤ max HP (max (4 * L + C) 2) * q / T a
    have hT0 : 0 < T a := one_pos.trans_le (hT1 a)
    have hpb : p ∈ Ω.boundary := closure_weight_subset _ hp
    have hdist : Dist.dist p (c a) ≤ 4 * q ^ 2 := by
      rw [dist_comm]
      exact dist_le_of_mem_closure_weight (hcd a) hp
    have hqT : q ^ 2 ≤ q / T a := by
      rw [le_div_iff₀ hT0, pow_two, mul_assoc]
      refine mul_le_of_le_one_right hq.le ?_
      calc q * T a ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left (hT2 a) hq.le
        _ = 1 := mul_inv_cancel₀ hq.ne'
    have h1 : ‖Ω.normal p - Ω.normal (c a)‖ ≤ 4 * L * (q / T a) := by
      refine (hlip p hpb _ (hc a)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hdist.trans
        (mul_le_mul_of_nonneg_left hqT (by norm_num))) hL).trans_eq (by ring)
    calc ‖Ω.normal p - ν a‖
        ≤ ‖Ω.normal p - Ω.normal (c a)‖ + ‖Ω.normal (c a) - ν a‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4 * L * (q / T a) + C * q / T a := add_le_add h1 (hr a).1
      _ = (4 * L + C) * (q / T a) := by ring
      _ ≤ max HP (max (4 * L + C) 2) * (q / T a) := by
          have := div_nonneg hq.le hT0.le
          gcongr
          exact le_max_of_le_right (le_max_left _ _)
      _ = max HP (max (4 * L + C) 2) * q / T a := by ring
  · exact hsmooth
  · intro a i p hp
    change (q ^ 3 * T a) ^ i * ‖iteratedFDeriv ℝ i (φ a ∘ col.foot) p‖ ≤ HsP i
    have hT0 : 0 < T a := one_pos.trans_le (hT1 a)
    have h1 : q ^ 3 * T a ≤ q ^ 2 := by
      calc q ^ 3 * T a ≤ q ^ 3 * q⁻¹ := mul_le_mul_of_nonneg_left (hT2 a) (by positivity)
        _ = q ^ 2 := by field_simp
    refine le_trans ?_ (hbound a i p hp)
    gcongr
  · intro a k' hk'
    change (max HP (max (4 * L + C) 2) * T a * ‖lattice k'‖ ^ 1)⁻¹ ≤ ‖project (ν a) (lattice k')‖
    have hT0 : 0 < T a := one_pos.trans_le (hT1 a)
    have hk0 : 0 < ‖lattice k'‖ := by
      refine norm_pos_iff.2 fun h => hk' ?_
      rw [h]
      simp [project]
    refine le_trans ?_ ((hr a).2 k' hk')
    rw [pow_one]
    gcongr
    exact le_max_of_le_right (le_max_right _ _)
  · intro a b hab
    exact absurd hab (lt_irrefl 0)

end Admissible

public theorem Expansion.AdmissibleExists.proof : Expansion.AdmissibleExists.Stmt := by
  intro d Ω col hd J
  obtain ⟨H, Hs, q₀, hq₀, hbase⟩ := Admissible.base col hd
  obtain ⟨H', Hs', hext⟩ := Admissible.extend col hd 0 1 H Hs J (Nat.zero_le _)
  refine ⟨H', Hs', min 1 (q₀ ^ 4), lt_min one_pos (by positivity), fun ε hε => ?_⟩
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hq : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε.1 _
  have hq1 : ε ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε.1.le hε1 (by norm_num)
  have hqq : ε ^ (1 / 4 : ℝ) ≤ q₀ := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq₀.le ?_
    rw [← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hε.1.le]
    norm_num
    exact hε.2.le.trans (min_le_right _ _)
  obtain ⟨P, hP, hP'⟩ := hbase _ hq hqq hq1
  obtain ⟨P', h1, h2, h3⟩ := hext _ hq hq1 P hP
  refine ⟨P', h1, fun β => ⟨fun p _ => ?_, ?_⟩⟩
  · rcases (h3 β).2 with h | h
    · obtain ⟨e, he, hs⟩ := h2
      obtain ⟨α, rfl⟩ := hs β h
      rw [(he α).2.1]
      exact (hP' α).1 p
    · exact h p
  · obtain ⟨α, hα⟩ := (h3 β).1
    obtain ⟨k, r, hk⟩ := (hP' α).2
    exact ⟨k, r, hα.trans hk⟩

end BoundaryLayers
