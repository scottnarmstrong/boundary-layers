/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Statements.Expansion.Layers
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
import BoundaryLayers.Proofs.Expansion.LayerCalculus.FreeTrace

/-! The boundary values of `v_j`, extended along the normals. Expansion paper, (7.5). -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

public theorem Expansion.StageTrace.of_inputs (hY : Expansion.FreeTrace.Stmt) : Expansion.StageTrace.Stmt := by
  classical
  intro d m Ω col hd L H σ j r hj C₀ hC₀
  obtain ⟨CF, hCF, hfree⟩ := hY (m := m) Ω col hd (max 1 H) (le_max_left _ _) σ r
  set H' := max 1 H with hH'
  have hH'1 : 1 ≤ H' := le_max_left _ _
  refine ⟨((j : ℝ) + 1) * H' * (H' ^ r * (CF * C₀)), by positivity, 1, one_pos, ?_⟩
  intro q hq Hs P hP E Θ hE p s hp hs
  have hq0 : 0 < q := hq.1
  have hq1 : q ≤ 1 := hq.2.le
  have hradius : col.region ⊆ thickening (2 * col.radius) Ω.boundary :=
    thickening_mono (by linarith [col.radius_pos]) _
  have hp2 := hradius hp
  have hfootb : col.foot p ∈ Ω.boundary := col.foot_mem_boundary hp2
  have hreg : IsOpen col.region := isOpen_thickening
  have hbdry : Ω.boundary ⊆ col.region := self_subset_thickening col.radius_pos _
  have hclosedb : IsClosed Ω.boundary := isClosed_frontier
  -- the constant `H` is at least one, since the boundary is not empty
  have hHH : H' = H := by
    refine max_eq_right ?_
    have hsum := hP.partition 0 (Nat.zero_le _) _ hfootb
    have hne : ∃ α ∈ Finset.univ.filter (fun α => P.birth α = 0), P.weight α (col.foot p) ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero h] at hsum
      exact zero_ne_one hsum
    obtain ⟨α, hα, hw⟩ := hne
    have hpos : 0 < Set.ncard {α | P.birth α = 0 ∧ col.foot p ∈ P.support Ω α} :=
      (Set.ncard_pos (Set.toFinite _)).2
        ⟨α, (Finset.mem_filter.1 hα).2, subset_closure ⟨hfootb, hw⟩⟩
    exact (Nat.one_le_cast.2 hpos).trans (hP.overlap 0 (Nat.zero_le _) _)
  -- the value of the frozen constant does not matter below
  have hfrozen : ∀ α, FrozenPiece Ω q H' σ (P.support Ω α) (P.ref α) (P.scale α) := by
    intro α
    have hT := hP.scale_mem α
    have hT0 : 0 < P.scale α := lt_of_lt_of_le one_pos hT.1
    refine ⟨⟨hq0, hq1⟩, closure_minimal (fun _ h => h.1) hclosedb, isClosed_closure, hP.ref_unit α, hT, ?_, ?_⟩
    · intro p' hp'
      rw [hHH]
      exact hP.ref_close α p' hp'
    · intro k hk
      rw [hHH]
      exact hP.gap α k hk
  have hb0 : 0 < q ^ 3 := by positivity
  have hs0 : 0 < s := by
    rcases hs with rfl | ⟨β, -, rfl, -⟩
    · exact hb0
    · exact mul_pos hb0 (lt_of_lt_of_le one_pos (hP.scale_mem β).1)
  set trace : Fin P.card → Point d → Value m :=
    fun α p => E.b α j (col.foot p, (q ^ 4)⁻¹ • col.foot p) with htrace
  set I := Finset.univ.filter fun α => P.birth α ≤ j with hI
  set I' := I.filter fun α => col.foot p ∈ P.support Ω α with hI'
  have hsmooth : ∀ α ∈ I, ContDiffAt ℝ ∞ (trace α) p := by
    intro α hα
    have hpb := hE α (Finset.mem_filter.1 hα).2
    obtain ⟨U, hU, hsub, hc⟩ := hpb.tail_field.smooth
    have h1 : ContDiffAt ℝ ∞ (E.b α j) (col.foot p, (q ^ 4)⁻¹ • col.foot p) :=
      hc.contDiffAt (hU.mem_nhds (hsub ⟨hbdry hfootb, mem_univ _⟩))
    have h2 := col.contDiffAt_foot hp2
    exact h1.comp p (h2.prodMk (h2.const_smul _))
  have hzero : ∀ α ∈ I, col.foot p ∉ P.support Ω α → trace α =ᶠ[𝓝 p] 0 := by
    intro α hα hnot
    have hpb := hE α (Finset.mem_filter.1 hα).2
    have hcont : ContinuousAt col.foot p := (col.contDiffAt_foot hp2).continuousAt
    have hopen : (P.support Ω α)ᶜ ∈ 𝓝 (col.foot p) := isClosed_closure.isOpen_compl.mem_nhds hnot
    filter_upwards [hcont.preimage_mem_nhds hopen, hreg.mem_nhds hp] with x hx hxr
    have hxb := col.foot_mem_boundary (hradius hxr)
    refine hpb.tail_field.support _ (hbdry hxb) ?_ _
    rw [col.foot_of_mem_boundary hxb]
    exact hx
  -- only the pieces which contain the foot point contribute
  have hlocal : (fun x => ∑ α ∈ I, trace α x) =ᶠ[𝓝 p] fun x => ∑ α ∈ I', trace α x := by
    have : ∀ᶠ x in 𝓝 p, ∀ α ∈ I, col.foot p ∉ P.support Ω α → trace α x = 0 := by
      refine (eventually_all_finset I).2 fun α hα => ?_
      by_cases h : col.foot p ∈ P.support Ω α
      · exact Eventually.of_forall fun _ h' => (h' h).elim
      · filter_upwards [hzero α hα h] with x hx _
        exact hx
    filter_upwards [this] with x hx
    exact (Finset.sum_filter_of_ne fun α hα hne => by_contra fun h => hne (hx α hα h)).symm
  have hcard : (I'.card : ℝ) ≤ ((j : ℝ) + 1) * H' := by
    have h1 : I'.card = ∑ l ∈ Finset.range (j + 1), (I'.filter fun α => P.birth α = l).card :=
      Finset.card_eq_sum_card_fiberwise fun α hα =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 (Finset.mem_filter.1 hα).1).2)
    have h2 : ∀ l ∈ Finset.range (j + 1), ((I'.filter fun α => P.birth α = l).card : ℝ) ≤ H' := by
      intro l hl
      have hlL : l ≤ L := (Nat.le_of_lt_succ (Finset.mem_range.1 hl)).trans hj
      rw [hHH]
      refine le_trans ?_ (hP.overlap l hlL (col.foot p))
      rw [← Set.ncard_coe_finset]
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun α hα => ?_) (Set.toFinite _))
      rw [Finset.coe_filter] at hα
      exact ⟨hα.2, (Finset.mem_filter.1 hα.1).2⟩
    rw [h1, Nat.cast_sum]
    refine (Finset.sum_le_sum h2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
  -- each term
  have hterm : ∀ α ∈ I', ∀ i ≤ r, s ^ i * ‖iteratedFDeriv ℝ i (trace α) p‖ ≤ H' ^ r * (CF * (C₀ * Θ)) := by
    intro α hα i hi
    have hαI := (Finset.mem_filter.1 hα).1
    have hbirth : P.birth α ≤ j := (Finset.mem_filter.1 hαI).2
    have hpb := hE α hbirth
    have hT := (hP.scale_mem α).1
    have hlam : 0 ≤ q ^ 3 * P.scale α := mul_nonneg hb0.le (le_trans zero_le_one hT)
    have h1 := hfree q _ _ _ (hfrozen α) (E.b α j) (C₀ * Θ) hpb.tail_field hpb.free hpb.tail
    have h2 := (JetBound.smul_id_iff.1 h1) i hi p hp
    rw [abs_of_nonneg hlam] at h2
    have hsle : s ≤ H' * (q ^ 3 * P.scale α) := by
      rcases hs with rfl | ⟨β, hβ, rfl, p', hp', hdist⟩
      · calc q ^ 3 = 1 * (q ^ 3 * 1) := by ring
          _ ≤ H' * (q ^ 3 * P.scale α) := by gcongr
      · have hbeta : P.scale β ≤ H * P.scale α := by
          refine hP.later_shorter α β (lt_of_le_of_lt hbirth hβ) ⟨_, (Finset.mem_filter.1 hα).2, p', hp', ?_⟩
          exact hdist.trans (by linarith [sq_nonneg q])
        rw [← hHH] at hbeta
        calc q ^ 3 * P.scale β ≤ q ^ 3 * (H' * P.scale α) := by gcongr
          _ = H' * (q ^ 3 * P.scale α) := by ring
    have hnn : 0 ≤ CF * (C₀ * Θ) := le_trans (mul_nonneg (pow_nonneg hlam _) (norm_nonneg _)) h2
    calc s ^ i * ‖iteratedFDeriv ℝ i (trace α) p‖
        ≤ (H' * (q ^ 3 * P.scale α)) ^ i * ‖iteratedFDeriv ℝ i (trace α) p‖ := by gcongr
      _ = H' ^ i * ((q ^ 3 * P.scale α) ^ i * ‖iteratedFDeriv ℝ i (trace α) p‖) := by rw [mul_pow, mul_assoc]
      _ ≤ H' ^ r * (CF * (C₀ * Θ)) :=
        mul_le_mul (pow_le_pow_right₀ hH'1 hi) h2 (mul_nonneg (pow_nonneg hlam _) (norm_nonneg _))
          (pow_nonneg (zero_le_one.trans hH'1) _)
  -- the constant of the free trace is non-negative, also if no piece contains the foot point
  have hΘ : 0 ≤ Θ := by
    have hsum := hP.partition 0 (Nat.zero_le _) _ hfootb
    have hne : ∃ α ∈ Finset.univ.filter (fun α => P.birth α = 0), P.weight α (col.foot p) ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero h] at hsum
      exact zero_ne_one hsum
    obtain ⟨α, hα, -⟩ := hne
    have hbirth : P.birth α ≤ j := by
      rw [(Finset.mem_filter.1 hα).2]
      exact Nat.zero_le _
    have h := (hE α hbirth).tail.norm_apply (z := (col.foot p, 0)) ⟨hbdry hfootb, mem_univ _⟩
    exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) hC₀
  rw [JetBound.smul_id_iff]
  intro i hi z hz
  rw [mem_singleton_iff.1 hz, abs_of_pos hs0]
  have hfun : (fun x => ∑ α with P.birth α ≤ j, E.b α j (col.foot x, (q ^ 4)⁻¹ • col.foot x)) =
      fun x => ∑ α ∈ I, trace α x := rfl
  have hsm' : ∀ α ∈ I', ContDiffAt ℝ (i : ℕ∞ω) (trace α) p := fun α hα =>
    (hsmooth α (Finset.mem_filter.1 hα).1).of_le (by exact_mod_cast le_top)
  rw [hfun, (hlocal.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_sum_apply hsm']
  calc s ^ i * ‖∑ α ∈ I', iteratedFDeriv ℝ i (trace α) p‖
      ≤ ∑ α ∈ I', s ^ i * ‖iteratedFDeriv ℝ i (trace α) p‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hs0.le _)
    _ ≤ ∑ _α ∈ I', H' ^ r * (CF * (C₀ * Θ)) := Finset.sum_le_sum fun α hα => hterm α hα i hi
    _ = (I'.card : ℝ) * (H' ^ r * (CF * (C₀ * Θ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((j : ℝ) + 1) * H') * (H' ^ r * (CF * (C₀ * Θ))) := by
        have : 0 ≤ H' := zero_le_one.trans hH'1
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((j : ℝ) + 1) * H' * (H' ^ r * (CF * C₀)) * Θ := by ring

public theorem Expansion.StageTrace.proof : Expansion.StageTrace.Stmt :=
  Expansion.StageTrace.of_inputs Expansion.FreeTrace.proof

end BoundaryLayers
