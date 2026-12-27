/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Admissible.Basic
public import BoundaryLayers.Statements.Expansion.Choices
public import BoundaryLayers.Statements.Main.Expansion
import BoundaryLayers.Proofs.Expansion.Choices.Partition

/-! Extension of an admissible family to higher orders. Every new piece takes the normal and the
scale of an earlier piece near it, with the smallest scale. Expansion paper, Proposition 2.2. -/

open Set Filter Metric
open scoped ContDiff Topology

namespace BoundaryLayers.Admissible

variable {d : ℕ} {Ω : SmoothDomain d}

/-- One more order. The pieces of the partition `φ` are added with the order `J + 1`. -/
private theorem step {col : Collar Ω} {q : ℝ} {J σ N : ℕ} {H H' L HP : ℝ} {Hs HsP : ℕ → ℝ}
    {P : Patches d} (hq : 0 < q) (hP : Admissible col q J H Hs σ P)
    (hH : 0 < H) (hHH : H ≤ H') (hHP : HP ≤ H') (hHL : H + 9 * L ≤ H') (hL : 0 ≤ L)
    (hlip : ∀ p ∈ Ω.boundary, ∀ p' ∈ Ω.boundary, ‖Ω.normal p - Ω.normal p'‖ ≤ L * dist p p')
    (φ : Fin N → Point d → ℝ) (hpos : ∀ a p, 0 ≤ φ a p)
    (hsum : ∀ p ∈ Ω.boundary, ∑ a, φ a p = 1)
    (hdiam : ∀ a, ∃ p ∈ Ω.boundary, φ a p ≠ 0 ∧
      ∀ p' ∈ Ω.boundary, φ a p' ≠ 0 → Dist.dist p p' ≤ 4 * q ^ 2)
    (hover : ∀ p, (Set.ncard {a | p ∈ closure {p' ∈ Ω.boundary | φ a p' ≠ 0}} : ℝ) ≤ HP)
    (hsmooth : ∀ a, ContDiffOn ℝ ∞ (φ a ∘ col.foot) col.region)
    (hbound : ∀ a (i : ℕ), ∀ p ∈ col.region,
      (q ^ 2) ^ i * ‖iteratedFDeriv ℝ i (φ a ∘ col.foot) p‖ ≤ HsP i) :
    ∃ P' : Patches d, Admissible col q (J + 1) H' (fun i => max (Hs i) (HsP i)) σ P' ∧
      Extends J P P' ∧
      ∀ β, (∃ α, P'.ref β = P.ref α) ∧ (P'.birth β ≤ J ∨ ∀ p, 0 ≤ P'.weight β p) := by
  -- the earlier piece which each new piece copies
  have choice : ∀ a, ∃ α : Fin P.card,
      (∃ p ∈ P.support Ω α, ∃ p' ∈ closure {p ∈ Ω.boundary | φ a p ≠ 0},
        Dist.dist p p' ≤ q ^ 2) ∧
      ∀ γ : Fin P.card, (∃ p ∈ P.support Ω γ, ∃ p' ∈ closure {p ∈ Ω.boundary | φ a p ≠ 0},
        Dist.dist p p' ≤ q ^ 2) → P.scale α ≤ P.scale γ := by
    intro a
    classical
    obtain ⟨c, hc, hca, -⟩ := hdiam a
    let s : Finset (Fin P.card) := Finset.univ.filter fun γ =>
      ∃ p ∈ P.support Ω γ, ∃ p' ∈ closure {p ∈ Ω.boundary | φ a p ≠ 0}, Dist.dist p p' ≤ q ^ 2
    have hs : s.Nonempty := by
      have h1 := hP.partition 0 (Nat.zero_le _) c hc
      obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
      refine ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, subset_closure ⟨hc, hα⟩, c,
        subset_closure ⟨hc, hca⟩, ?_⟩⟩
      rw [dist_self]
      positivity
    obtain ⟨α, hα, hmin⟩ := s.exists_min_image P.scale hs
    exact ⟨α, (Finset.mem_filter.1 hα).2,
      fun γ hγ => hmin γ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩)⟩
  choose κ hnear hmin using choice
  let P' : Patches d :=
    { card := P.card + N
      birth := Fin.append P.birth fun _ => J + 1
      weight := Fin.append P.weight φ
      ref := Fin.append P.ref fun a => P.ref (κ a)
      scale := Fin.append P.scale fun a => P.scale (κ a) }
  have bl : ∀ α, P'.birth (Fin.castAdd N α) = P.birth α :=
    fun α => Fin.append_left P.birth (fun _ : Fin N => J + 1) α
  have br : ∀ a, P'.birth (Fin.natAdd P.card a) = J + 1 :=
    fun a => Fin.append_right P.birth (fun _ : Fin N => J + 1) a
  have wl : ∀ α, P'.weight (Fin.castAdd N α) = P.weight α := fun α => Fin.append_left P.weight φ α
  have wr : ∀ a, P'.weight (Fin.natAdd P.card a) = φ a := fun a => Fin.append_right P.weight φ a
  have rl : ∀ α, P'.ref (Fin.castAdd N α) = P.ref α :=
    fun α => Fin.append_left P.ref (fun a => P.ref (κ a)) α
  have rr : ∀ a, P'.ref (Fin.natAdd P.card a) = P.ref (κ a) :=
    fun a => Fin.append_right P.ref (fun a => P.ref (κ a)) a
  have sl : ∀ α, P'.scale (Fin.castAdd N α) = P.scale α :=
    fun α => Fin.append_left P.scale (fun a => P.scale (κ a)) α
  have sr : ∀ a, P'.scale (Fin.natAdd P.card a) = P.scale (κ a) :=
    fun a => Fin.append_right P.scale (fun a => P.scale (κ a)) a
  have pl : ∀ α, P'.support Ω (Fin.castAdd N α) = P.support Ω α := fun α => by
    simp only [Patches.support, wl]
  have pr : ∀ a, P'.support Ω (Fin.natAdd P.card a) = closure {p ∈ Ω.boundary | φ a p ≠ 0} :=
    fun a => by simp only [Patches.support, wr]
  have cases : ∀ {motive : Fin P'.card → Prop}, (∀ α, motive (Fin.castAdd N α)) →
      (∀ a, motive (Fin.natAdd P.card a)) → ∀ β, motive β :=
    fun hl hr β => Fin.addCases (m := P.card) (n := N) hl hr β
  have hext : Extends J P P' := by
    refine ⟨⟨Fin.castAdd N, Fin.castAdd_injective _ _⟩, fun α => ⟨bl α, wl α, rl α, sl α⟩, ?_⟩
    refine cases (fun α _ => ⟨α, rfl⟩) fun a ha => ?_
    rw [br] at ha
    omega
  have href : ∀ β, (∃ α, P'.ref β = P.ref α) ∧ (P'.birth β ≤ J ∨ ∀ p, 0 ≤ P'.weight β p) := by
    refine cases (fun α => ⟨⟨α, rl α⟩, Or.inl ?_⟩) fun a => ⟨⟨κ a, rr a⟩, Or.inr ?_⟩
    · rw [bl]
      exact hP.birth_le α
    · rw [wr]
      exact hpos a
  refine ⟨P', ?_, hext, href⟩
  constructor
  · refine cases (fun α => ?_) fun a => ?_
    · rw [bl]
      exact (hP.birth_le α).trans (Nat.le_succ _)
    · rw [br]
  · intro l hl p hp
    rw [Finset.sum_filter]
    change ∑ β : Fin (P.card + N), (if P'.birth β = l then P'.weight β p else 0) = 1
    rw [Fin.sum_univ_add]
    simp only [bl, br, wl, wr]
    rcases Nat.lt_or_ge J l with h | h
    · obtain rfl : l = J + 1 := by omega
      rw [Finset.sum_eq_zero, zero_add]
      · simpa using hsum p hp
      · intro α _
        have := hP.birth_le α
        rw [ite_eq_right (by omega)]
    · have h' : ¬ J + 1 = l := by omega
      simp only [h', ite_false, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_filter]
      exact hP.partition l h p hp
  · intro l hl p
    rcases Nat.lt_or_ge J l with h | h
    · obtain rfl : l = J + 1 := by omega
      have e : {β | P'.birth β = J + 1 ∧ p ∈ P'.support Ω β} =
          Fin.natAdd P.card '' {a | p ∈ closure {p' ∈ Ω.boundary | φ a p' ≠ 0}} := by
        ext β
        revert β
        refine cases (fun α => ?_) fun a => ?_
        · refine iff_of_false (fun h1 => ?_) fun ⟨a, _, h1⟩ => ?_
          · have := hP.birth_le α
            have h2 := h1.1
            rw [bl] at h2
            omega
          · have := congrArg Fin.val h1
            simp only [Fin.val_natAdd, Fin.val_castAdd] at this
            omega
        · have hinj : Function.Injective (Fin.natAdd P.card : Fin N → _) :=
            Fin.natAdd_injective _ _
          refine Iff.trans ?_ (hinj.mem_set_image).symm
          change (P'.birth _ = J + 1 ∧ p ∈ P'.support Ω _) ↔ _
          rw [br, pr]
          exact and_iff_right rfl
      rw [e, Set.ncard_image_of_injective _ (Fin.natAdd_injective _ _)]
      exact (hover p).trans hHP
    · have e : {β | P'.birth β = l ∧ p ∈ P'.support Ω β} =
          Fin.castAdd N '' {α | P.birth α = l ∧ p ∈ P.support Ω α} := by
        ext β
        revert β
        refine cases (fun α => ?_) fun a => ?_
        · have hinj : Function.Injective (Fin.castAdd N : Fin P.card → _) :=
            Fin.castAdd_injective _ _
          refine Iff.trans ?_ (hinj.mem_set_image).symm
          change (P'.birth _ = l ∧ p ∈ P'.support Ω _) ↔ _
          rw [bl, pl]
          rfl
        · refine iff_of_false (fun h1 => ?_) fun ⟨α, _, h1⟩ => ?_
          · have h2 := h1.1
            rw [br] at h2
            omega
          · have := congrArg Fin.val h1
            simp only [Fin.val_natAdd, Fin.val_castAdd] at this
            omega
      rw [e, Set.ncard_image_of_injective _ (Fin.castAdd_injective _ _)]
      exact (hP.overlap l h p).trans hHH
  · refine cases (fun α => ?_) fun a => ?_
    · rw [rl]
      exact hP.ref_unit α
    · rw [rr]
      exact hP.ref_unit _
  · refine cases (fun α => ?_) fun a => ?_
    · rw [sl]
      exact hP.scale_mem α
    · rw [sr]
      exact hP.scale_mem _
  · refine cases (fun α p hp => ?_) fun a p hp => ?_
    · rw [pl] at hp
      rw [rl, sl]
      have hT := (hP.scale_mem α).1
      refine (hP.ref_close α p hp).trans ?_
      gcongr
    · rw [pr] at hp
      rw [rr, sr]
      obtain ⟨p₁, hp₁, p₂, hp₂, h12⟩ := hnear a
      obtain ⟨c, -, -, hc⟩ := hdiam a
      have hT := hP.scale_mem (κ a)
      have hT0 : 0 < P.scale (κ a) := one_pos.trans_le hT.1
      have hpb : p ∈ Ω.boundary := closure_weight_subset _ hp
      have hp₁b : p₁ ∈ Ω.boundary := closure_weight_subset _ hp₁
      have hdist : Dist.dist p p₁ ≤ 9 * q ^ 2 := by
        have h1 := dist_le_of_mem_closure_weight hc hp
        have h2 := dist_le_of_mem_closure_weight hc hp₂
        have h3 := dist_triangle4 p c p₂ p₁
        rw [dist_comm p c, dist_comm p₂ p₁] at h3
        linarith
      have hqT : q ^ 2 ≤ q / P.scale (κ a) := by
        rw [le_div_iff₀ hT0, pow_two, mul_assoc]
        refine mul_le_of_le_one_right hq.le ?_
        calc q * P.scale (κ a) ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left hT.2 hq.le
          _ = 1 := mul_inv_cancel₀ hq.ne'
      have h1 : ‖Ω.normal p - Ω.normal p₁‖ ≤ 9 * L * (q / P.scale (κ a)) := by
        refine (hlip p hpb p₁ hp₁b).trans ?_
        refine (mul_le_mul_of_nonneg_left (hdist.trans
          (mul_le_mul_of_nonneg_left hqT (by norm_num))) hL).trans_eq (by ring)
      calc ‖Ω.normal p - P.ref (κ a)‖
          ≤ ‖Ω.normal p - Ω.normal p₁‖ + ‖Ω.normal p₁ - P.ref (κ a)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 9 * L * (q / P.scale (κ a)) + H * q / P.scale (κ a) :=
            add_le_add h1 (hP.ref_close _ _ hp₁)
        _ = (H + 9 * L) * (q / P.scale (κ a)) := by ring
        _ ≤ H' * (q / P.scale (κ a)) := by
            have := div_nonneg hq.le hT0.le
            gcongr
        _ = H' * q / P.scale (κ a) := by ring
  · refine cases (fun α => ?_) fun a => ?_
    · rw [wl]
      exact hP.weight_smooth α
    · rw [wr]
      exact hsmooth a
  · refine cases (fun α i p hp => ?_) fun a i p hp => ?_
    · rw [wl, sl]
      exact (hP.weight_bound α i p hp).trans (le_max_left _ _)
    · rw [wr, sr]
      have hT := hP.scale_mem (κ a)
      have hT0 : 0 < P.scale (κ a) := one_pos.trans_le hT.1
      have h1 : q ^ 3 * P.scale (κ a) ≤ q ^ 2 := by
        calc q ^ 3 * P.scale (κ a) ≤ q ^ 3 * q⁻¹ :=
              mul_le_mul_of_nonneg_left hT.2 (by positivity)
          _ = q ^ 2 := by field_simp
      refine le_trans ?_ ((hbound a i p hp).trans (le_max_right _ _))
      gcongr
  · have key : ∀ α : Fin P.card, ∀ k : Fin d → ℤ, project (P.ref α) (lattice k) ≠ 0 →
        (H' * P.scale α * ‖lattice k‖ ^ σ)⁻¹ ≤ ‖project (P.ref α) (lattice k)‖ := by
      intro α k hk
      have hT0 : 0 < P.scale α := one_pos.trans_le (hP.scale_mem α).1
      have hk0 : 0 < ‖lattice k‖ := by
        refine norm_pos_iff.2 fun h => hk ?_
        rw [h]
        simp [project]
      refine le_trans ?_ (hP.gap α k hk)
      gcongr
    refine cases (fun α => ?_) fun a => ?_
    · rw [rl, sl]
      exact key α
    · rw [rr, sr]
      exact key _
  · refine cases (fun α => ?_) fun a => ?_
    · refine cases (fun β hlt hd => ?_) fun b _ hd => ?_
      · rw [bl, bl] at hlt
        rw [pl, pl] at hd
        rw [sl, sl]
        have hT0 : 0 ≤ P.scale α := zero_le_one.trans (hP.scale_mem α).1
        exact (hP.later_shorter α β hlt hd).trans (mul_le_mul_of_nonneg_right hHH hT0)
      · rw [pl, pr] at hd
        rw [sl, sr]
        have hT0 : 0 ≤ P.scale α := zero_le_one.trans (hP.scale_mem α).1
        have h1 : 1 ≤ H' := by
          obtain ⟨c, hc, -⟩ := hdiam b
          have h3 := hP.partition 0 (Nat.zero_le _) c hc
          obtain ⟨γ, hγ, hγ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h3.trans_ne one_ne_zero)
          have h4 : 0 < Set.ncard {β | P.birth β = 0 ∧ c ∈ P.support Ω β} :=
            (Set.ncard_pos (Set.toFinite _)).2
              ⟨γ, (Finset.mem_filter.1 hγ).2, subset_closure ⟨hc, hγ0⟩⟩
          have h5 : (1 : ℝ) ≤ Set.ncard {β | P.birth β = 0 ∧ c ∈ P.support Ω β} := by
            exact_mod_cast h4
          exact (h5.trans (hP.overlap 0 (Nat.zero_le _) c)).trans hHH
        exact (hmin b α hd).trans (le_mul_of_one_le_left hT0 h1)
    · refine cases (fun β hlt _ => ?_) fun b hlt _ => ?_
      · rw [br, bl] at hlt
        have := hP.birth_le β
        omega
      · rw [br, br] at hlt
        omega

private theorem extends_trans {J J' : ℕ} {P P₁ P₂ : Patches d} (h : J ≤ J') (h1 : Extends J P P₁)
    (h2 : Extends J' P₁ P₂) : Extends J P P₂ := by
  obtain ⟨e, he, hs⟩ := h1
  obtain ⟨f, hf, ht⟩ := h2
  refine ⟨e.trans f, fun α => ?_, fun β hβ => ?_⟩
  · obtain ⟨b1, w1, r1, s1⟩ := he α
    obtain ⟨b2, w2, r2, s2⟩ := hf (e α)
    exact ⟨b2.trans b1, w2.trans w1, r2.trans r1, s2.trans s1⟩
  · obtain ⟨γ, rfl⟩ := ht β (hβ.trans h)
    obtain ⟨α, rfl⟩ := hs γ (by rwa [(hf γ).1] at hβ)
    exact ⟨α, rfl⟩

/-- Extension to every higher order, keeping track of the new weights and normals. -/
public theorem extend (col : Collar Ω) (hd : 2 ≤ d) (J σ : ℕ) (H : ℝ) (Hs : ℕ → ℝ) (B : ℕ)
    (hJB : J ≤ B) :
    ∃ (H' : ℝ) (Hs' : ℕ → ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ P, Admissible col q J H Hs σ P →
      ∃ P', Admissible col q B H' Hs' σ P' ∧ Extends J P P' ∧
        ∀ β, (∃ α, P'.ref β = P.ref α) ∧ (P'.birth β ≤ J ∨ ∀ p, 0 ≤ P'.weight β p) := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_normal col
  obtain ⟨HP, HsP, hpart⟩ := Expansion.BoundaryPartition.proof Ω col hd
  induction B, hJB using Nat.le_induction with
  | base =>
    refine ⟨H, Hs, fun q _ _ P hP => ⟨P, hP, ?_, fun β => ⟨⟨β, rfl⟩, Or.inl (hP.birth_le β)⟩⟩⟩
    exact ⟨Function.Embedding.refl _, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun β _ => ⟨β, rfl⟩⟩
  | succ B hJB ih =>
    obtain ⟨H₁, Hs₁, ih⟩ := ih
    refine ⟨max (max H₁ HP) (max (H₁ + 9 * L) 1), fun i => max (Hs₁ i) (HsP i),
      fun q hq hq1 P hP => ?_⟩
    obtain ⟨P₁, hP₁, hE₁, hR₁⟩ := ih q hq hq1 P hP
    have hq2 : q ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, pow_le_one₀ hq.le hq1⟩
    obtain ⟨N, φ, hpos, hsum, hdiam, hover, hsmooth, hbound⟩ := hpart _ hq2
    -- an admissible family forces `1 ≤ H₁`
    have hH₁ : 0 < H₁ := by
      obtain ⟨x, hx⟩ : Ω.boundary.Nonempty := by
        obtain ⟨y, hy⟩ := Ω.nonempty
        refine nonempty_frontier_iff.2 ⟨⟨y, hy⟩, fun h => ?_⟩
        have hb := Ω.bounded
        rw [h] at hb
        have : Nontrivial (Point d) := by
          have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
          infer_instance
        exact NormedSpace.unbounded_univ ℝ (Point d) hb
      have h3 := hP₁.partition 0 (Nat.zero_le _) x hx
      obtain ⟨γ, hγ, hγ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h3.trans_ne one_ne_zero)
      have h4 : 0 < Set.ncard {β | P₁.birth β = 0 ∧ x ∈ P₁.support Ω β} :=
        (Set.ncard_pos (Set.toFinite _)).2
          ⟨γ, (Finset.mem_filter.1 hγ).2, subset_closure ⟨hx, hγ0⟩⟩
      exact (Nat.cast_pos.2 h4).trans_le (hP₁.overlap 0 (Nat.zero_le _) x)
    obtain ⟨P₂, hP₂, hE₂, hR₂⟩ := step (H' := max (max H₁ HP) (max (H₁ + 9 * L) 1)) hq hP₁ hH₁
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_of_le_right (le_max_left _ _)) hL hlip φ hpos hsum hdiam hover hsmooth hbound
    refine ⟨P₂, hP₂, extends_trans hJB hE₁ hE₂, fun β => ⟨?_, ?_⟩⟩
    · obtain ⟨γ, hγ⟩ := (hR₂ β).1
      obtain ⟨α, hα⟩ := (hR₁ γ).1
      exact ⟨α, hγ.trans hα⟩
    · rcases (hR₂ β).2 with h | h
      · obtain ⟨f, hf, ht⟩ := hE₂
        obtain ⟨γ, rfl⟩ := ht β h
        obtain ⟨b, w, -, -⟩ := hf γ
        rw [b, w]
        exact (hR₁ γ).2
      · exact Or.inr h

end BoundaryLayers.Admissible

namespace BoundaryLayers

/-- Every admissible family can be extended, from the form which is uniform in the lengths `q`.
Expansion paper, Proposition 2.2. -/
public theorem Expansion.AdmissibleExtend.of_inputs (hE : Expansion.Extension.Stmt) :
    Expansion.AdmissibleExtend.Stmt := by
  intro d Ω col hd
  obtain ⟨Cs, hC⟩ := hE Ω col hd
  refine ⟨Cs, fun J B hJB H => ?_⟩
  obtain ⟨H', h⟩ := hC J B hJB H
  exact ⟨H', fun ε hε Hs σ P hP => h _ ⟨Real.rpow_pos_of_pos hε.1 _,
    Real.rpow_le_one hε.1.le hε.2 (by norm_num)⟩ Hs σ P hP⟩

end BoundaryLayers
