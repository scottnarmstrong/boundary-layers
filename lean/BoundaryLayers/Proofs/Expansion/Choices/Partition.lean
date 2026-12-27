/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Choices
public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Partitions of unity on the boundary at every small length. Expansion paper, proof of Proposition 2.2. -/

open MeasureTheory Set Metric Filter
open scoped BigOperators ContDiff ENNReal Topology Nat

noncomputable section

namespace BoundaryLayers.Choices

variable {d : ℕ}

/-- Points of a ball of radius `2 s` with mutual distances at least `s` are at most `5 ^ d`. -/
private theorem card_le_of_separated {ι : Type*} (t : Finset ι) (c : ι → Point d) (x : Point d) {s : ℝ}
    (hs : 0 < s) (hsep : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s ≤ dist (c a) (c b))
    (hmem : ∀ a ∈ t, dist (c a) x ≤ 2 * s) : t.card ≤ 5 ^ d := by
  have hdisj : (t : Set ι).PairwiseDisjoint fun a => ball (c a) (s / 2) := by
    intro a ha b hb hab
    exact ball_disjoint_ball (by linarith [hsep a ha b hb hab])
  have hsub : (⋃ a ∈ t, ball (c a) (s / 2)) ⊆ ball x (s / 2 * 5) := by
    refine iUnion₂_subset fun a ha => ball_subset_ball' ?_
    linarith [hmem a ha]
  have h1 := measure_mono (μ := (volume : Measure (Point d))) hsub
  rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball] at h1
  have h2 : ∀ a ∈ t, volume (ball (c a) (s / 2)) = volume (ball (0 : Point d) (s / 2)) :=
    fun a _ => Measure.addHaar_ball_center _ _ _
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm (s / 2),
    Measure.addHaar_ball_mul_of_pos volume x (show (0 : ℝ) < 5 by norm_num),
    finrank_euclideanSpace_fin] at h1
  have h3 := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : Point d)
    (show 0 < s / 2 by positivity)).ne' measure_ball_lt_top.ne).1 h1
  rw [show (5 : ℝ) ^ d = ((5 ^ d : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast] at h3
  exact_mod_cast h3

/-- A finite maximal `s`-separated subset of a compact set. -/
private theorem exists_net {K : Set (Point d)} (hK : IsCompact K) {s : ℝ} (hs : 0 < s) :
    ∃ t : Finset (Point d), ↑t ⊆ K ∧ (∀ a ∈ t, ∀ b ∈ t, a ≠ b → s ≤ dist a b) ∧
      ∀ p ∈ K, ∃ a ∈ t, dist p a < s := by
  classical
  obtain ⟨u, -, hufin, hu⟩ := finite_cover_balls_of_compact hK (show 0 < s / 2 by positivity)
  let P : ℕ → Prop := fun n => ∃ t : Finset (Point d), ↑t ⊆ K ∧
    (∀ a ∈ t, ∀ b ∈ t, a ≠ b → s ≤ dist a b) ∧ t.card = n
  have hbound : ∀ n, P n → n ≤ hufin.toFinset.card := by
    rintro n ⟨t, htK, hsep, rfl⟩
    have hch : ∀ a ∈ t, ∃ y ∈ hufin.toFinset, dist a y < s / 2 := by
      intro a ha
      obtain ⟨y, hy, hay⟩ := mem_iUnion₂.1 (hu (htK ha))
      exact ⟨y, hufin.mem_toFinset.2 hy, hay⟩
    choose! f hf hfd using hch
    refine Finset.card_le_card_of_injOn f (fun a ha => hf a ha) fun a ha b hb hab => ?_
    by_contra hne
    have h1 := hsep a ha b hb hne
    have h2 := dist_triangle_right a b (f a)
    have h3 := hfd a ha
    have h4 := hfd b hb
    rw [← hab] at h4
    linarith
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨t, htK, hsep, hcard⟩ : P (Nat.findGreatest P hufin.toFinset.card) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨t, htK, hsep, fun p hp => ?_⟩
  by_contra hcon
  push Not at hcon
  have hpt : p ∉ t := fun h => by
    have := hcon p h
    rw [dist_self] at this
    linarith
  have hP : P (t.card + 1) := by
    refine ⟨insert p t, ?_, ?_, Finset.card_insert_of_notMem hpt⟩
    · rw [Finset.coe_insert]
      exact insert_subset hp htK
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hcon b hb'
      · rw [dist_comm]
        exact hcon a ha'
      · exact hsep a ha' b hb' hab
  have := Nat.le_findGreatest (hbound _ hP) hP
  omega

/-- The fixed bump function. -/
private def bump (d : ℕ) : ContDiffBump (0 : Point d) := ⟨1, 2, one_pos, one_lt_two⟩

private theorem exists_bound_bump (d i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Point d, ‖iteratedFDeriv ℝ i (bump d) x‖ ≤ C := by
  have h1 : ContDiff ℝ ∞ (bump d) := (bump d).contDiff
  obtain ⟨C, hC⟩ := (h1.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).bounded_above_of_compact_support
    ((bump d).hasCompactSupport.iteratedFDeriv i)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- Derivatives of `t⁻¹` at points `t ≥ 1`. -/
private theorem norm_iteratedFDeriv_inv_le (i : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) y‖ ≤ i ! := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
  have hy0 : 0 < y := one_pos.trans_le hy
  have h1 : ‖y ^ (-1 - (i : ℤ))‖ ≤ 1 := by
    rw [norm_zpow, Real.norm_of_nonneg hy0.le]
    exact zpow_le_one_of_nonpos₀ hy (by omega)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1

end BoundaryLayers.Choices

namespace BoundaryLayers

open Choices

/-- Expansion paper, proof of Proposition 2.2. -/
public theorem Expansion.BoundaryPartition.proof : Expansion.BoundaryPartition.Stmt := by
  intro d Ω col _
  classical
  choose Mf hMf using fun i => col.exists_bound_foot i
  choose Cχ hCχ0 hCχ using fun i => exists_bound_bump d i
  -- bounds which do not depend on `s`
  set M : ℕ → ℝ := fun n => 1 + ∑ i ∈ Finset.range (n + 1), |Mf i| with hM
  set K : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), Cχ i with hK
  set E : ℕ → ℝ := fun n => 1 + 5 ^ d * (n ! * K n * M n ^ n) with hE
  set Bi : ℕ → ℕ → ℝ := fun n k => k ! * k ! * (E n * M n) ^ k with hBi
  refine ⟨5 ^ d, fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (i ! * K i * M i ^ i) * Bi (n - i) (n - i), fun s hs => ?_⟩
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨t, htK, hsep, hcov⟩ := exists_net (Collar.isCompact_boundary Ω) hs0
  set c : Fin t.card → Point d := fun a => (t.equivFin.symm a : Point d) with hc
  have hct : ∀ a, c a ∈ t := fun a => (t.equivFin.symm a).2
  have hcinj : Function.Injective c := Subtype.val_injective.comp t.equivFin.symm.injective
  have hcsurj : ∀ q ∈ t, ∃ a, c a = q := fun q hq =>
    ⟨t.equivFin ⟨q, hq⟩, by simp [hc]⟩
  set ψ : Fin t.card → Point d → ℝ := fun a x => bump d (s⁻¹ • (x - c a)) with hψ
  set S : Point d → ℝ := fun x => ∑ a, ψ a x with hS
  have hψ0 : ∀ a x, 0 ≤ ψ a x := fun a x => (bump d).nonneg
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun a _ => hψ0 a x
  have hnorm : ∀ a x, ‖s⁻¹ • (x - c a) - 0‖ = dist x (c a) / s := fun a x => by
    rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div, dist_eq_norm]
  have hψ1 : ∀ a x, dist x (c a) ≤ s → ψ a x = 1 := by
    intro a x h
    refine (bump d).one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_eq_norm, hnorm]
    exact (div_le_one hs0).2 h
  have hψsupp : ∀ a x, ψ a x ≠ 0 → dist x (c a) < 2 * s := by
    intro a x h
    by_contra hcon
    refine h ((bump d).zero_of_le_dist ?_)
    rw [dist_eq_norm, hnorm]
    exact (le_div_iff₀ hs0).2 (not_lt.1 hcon)
  have hS1 : ∀ p ∈ Ω.boundary, 1 ≤ S p := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hcov p hp
    obtain ⟨a, rfl⟩ := hcsurj q hq
    rw [← hψ1 a p hpq.le]
    exact Finset.single_le_sum (f := fun b => ψ b p) (fun b _ => hψ0 b p) (Finset.mem_univ a)
  have hcount : ∀ x : Point d, (Finset.univ.filter fun a => dist (c a) x ≤ 2 * s).card ≤ 5 ^ d := by
    intro x
    refine card_le_of_separated _ c x hs0 (fun a _ b _ hab => ?_) fun a ha => (Finset.mem_filter.1 ha).2
    exact hsep _ (hct a) _ (hct b) (hcinj.ne hab)
  refine ⟨t.card, fun a x => ψ a x / S x, fun a p => div_nonneg (hψ0 a p) (hS0 p), ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [← Finset.sum_div]
    exact div_self (one_pos.trans_le (hS1 p hp)).ne'
  · intro a
    have hcb : c a ∈ Ω.boundary := htK (hct a)
    refine ⟨c a, hcb, ?_, fun p' _ h => ?_⟩
    · change ψ a (c a) / S (c a) ≠ 0
      rw [hψ1 a (c a) (by rw [dist_self]; exact hs0.le)]
      exact (div_pos one_pos (one_pos.trans_le (hS1 _ hcb))).ne'
    · have := hψsupp a p' (fun h0 => h (show ψ a p' / S p' = 0 by rw [h0, zero_div]))
      rw [dist_comm]
      linarith
  · intro p
    have hsub : {a | p ∈ closure {p' ∈ Ω.boundary | ψ a p' / S p' ≠ 0}} ⊆
        ↑(Finset.univ.filter fun a => dist (c a) p ≤ 2 * s) := by
      intro a ha
      have h1 : {p' ∈ Ω.boundary | ψ a p' / S p' ≠ 0} ⊆ closedBall (c a) (2 * s) := by
        intro p' hp'
        exact (hψsupp a p' (fun h0 => hp'.2 (by rw [h0, zero_div]))).le
      have h2 := closure_minimal h1 isClosed_closedBall ha
      rw [mem_closedBall, dist_comm] at h2
      simpa using h2
    have := ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [ncard_coe_finset] at this
    exact_mod_cast this.trans (hcount p)
  -- smoothness on the collar
  have hreg : col.region ⊆ thickening (2 * col.radius) Ω.boundary :=
    thickening_mono (by linarith [col.radius_pos]) _
  have hopen : IsOpen col.region := isOpen_thickening
  have hψs : ∀ a, ContDiffOn ℝ ∞ (fun x => ψ a (col.foot x)) col.region := by
    intro a
    exact (bump d).contDiff.comp_contDiffOn (((col.smooth.1.mono hreg).sub contDiffOn_const).const_smul s⁻¹)
  have hSs : ContDiffOn ℝ ∞ (fun x => S (col.foot x)) col.region :=
    ContDiffOn.sum fun a _ => hψs a
  have hSf : ∀ x ∈ col.region, 1 ≤ S (col.foot x) := fun x hx =>
    hS1 _ (col.foot_mem_boundary (hreg hx))
  have hSne : ∀ x ∈ col.region, S (col.foot x) ≠ 0 := fun x hx => (one_pos.trans_le (hSf x hx)).ne'
  have hIs : ContDiffOn ℝ ∞ (fun x => (S (col.foot x))⁻¹) col.region := hSs.inv hSne
  refine ⟨fun a => (hψs a).mul hIs, fun a n x hx => ?_⟩
  -- the derivative bounds
  have hM1 : ∀ n, 1 ≤ M n := fun n =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hK0 : ∀ n, 0 ≤ K n := fun n => Finset.sum_nonneg fun i _ => hCχ0 i
  have hE1 : ∀ n, 1 ≤ E n := fun n => by
    have := hK0 n
    have := zero_le_one.trans (hM1 n)
    exact le_add_of_nonneg_right (by positivity)
  -- the cut-off functions
  have hψd : ∀ b (n i : ℕ), i ≤ n →
      ‖iteratedFDeriv ℝ i (fun y => ψ b (col.foot y)) x‖ ≤ i ! * K n * (M n / s) ^ i := by
    intro b n i hin
    set G : Point d → Point d := fun y => s⁻¹ • (col.foot y - c b) with hG
    have hfoot : ContDiffAt ℝ ∞ col.foot x := col.contDiffAt_foot (hreg hx)
    have hGon : ContDiffOn ℝ ∞ G col.region :=
      ((col.smooth.1.mono hreg).sub contDiffOn_const).const_smul s⁻¹
    have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := bump d) (f := G) (n := i)
      (s := col.region) (t := univ) (x := x) (N := ∞) (C := K n) (D := M n / s)
      (bump d).contDiff.contDiffOn hGon (mod_cast le_top) uniqueDiffOn_univ hopen.uniqueDiffOn
      (mapsTo_univ _ _) hx (fun j hj => ?_) fun j hj1 hj => ?_
    · rwa [iteratedFDerivWithin_of_isOpen i hopen hx] at h
    · rw [iteratedFDerivWithin_univ]
      exact (hCχ j _).trans (Finset.single_le_sum (f := Cχ) (fun l _ => hCχ0 l)
        (Finset.mem_range.2 (by omega)))
    · rw [iteratedFDerivWithin_of_isOpen j hopen hx]
      have h1 : iteratedFDeriv ℝ j G x = s⁻¹ • iteratedFDeriv ℝ j col.foot x := by
        have hf : ContDiffAt ℝ j col.foot x := hfoot.of_le (mod_cast le_top)
        have h2 : G = s⁻¹ • (col.foot - fun _ => c b) := rfl
        have h3 : ContDiffAt ℝ j (col.foot - fun _ => c b) x := hf.sub contDiffAt_const
        rw [h2, iteratedFDeriv_const_smul_apply h3,
          iteratedFDeriv_sub_apply hf contDiffAt_const,
          iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, sub_zero]
      rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
      have h3 : ‖iteratedFDeriv ℝ j col.foot x‖ ≤ M n := by
        refine (hMf j x hx).trans ((le_abs_self _).trans ?_)
        refine (Finset.single_le_sum (f := fun l => |Mf l|) (fun l _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega : j < n + 1))).trans ?_
        exact le_add_of_nonneg_left zero_le_one
      have h4 : M n ≤ M n ^ j := le_self_pow₀ (hM1 n) (by omega)
      have h5 : s⁻¹ ≤ s⁻¹ ^ j := le_self_pow₀ ((one_le_inv₀ hs0).2 hs1) (by omega)
      rw [div_eq_mul_inv, mul_pow, mul_comm (M n ^ j)]
      exact mul_le_mul h5 (h3.trans h4) (norm_nonneg _) (by positivity)
  -- the sum
  have hSd : ∀ n i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun y => S (col.foot y)) x‖ ≤ (E n * M n / s) ^ i := by
    intro n i hi1 hin
    have h1 : iteratedFDeriv ℝ i (fun y => S (col.foot y)) x =
        ∑ b, iteratedFDeriv ℝ i (fun y => ψ b (col.foot y)) x :=
      iteratedFDeriv_fun_sum_apply fun b _ =>
        ((hψs b).contDiffAt (hopen.mem_nhds hx)).of_le (mod_cast le_top)
    have h2 : ∀ b, iteratedFDeriv ℝ i (fun y => ψ b (col.foot y)) x ≠ 0 →
        dist (c b) (col.foot x) ≤ 2 * s := by
      intro b hb
      by_contra hcon
      push Not at hcon
      have hfc : ContinuousAt col.foot x := (col.contDiffAt_foot (hreg hx)).continuousAt
      have hev : (fun y => ψ b (col.foot y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have : ∀ᶠ y in 𝓝 x, 2 * s < dist (c b) (col.foot y) :=
          (continuousAt_const.dist hfc).eventually_const_lt hcon
        filter_upwards [this] with y hy
        by_contra h
        have := hψsupp b _ h
        rw [dist_comm] at this
        linarith
      apply hb
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
    rw [h1, ← Finset.sum_filter_of_ne (p := fun b => dist (c b) (col.foot x) ≤ 2 * s)
      fun b _ hb => h2 b hb]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun b _ => hψd b n i hin).trans ?_
    rw [nsmul_eq_mul]
    have hKn := hK0 n
    have hMn := zero_le_one.trans (hM1 n)
    have h3 : (i ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hin
    have h4 : M n ^ i ≤ M n ^ n := pow_le_pow_right₀ (hM1 n) hin
    have h5 : (5 : ℝ) ^ d * (n ! * K n * M n ^ n) ≤ E n ^ i :=
      (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (hE1 n) (by omega))
    have h6 : ((Finset.univ.filter fun b => dist (c b) (col.foot x) ≤ 2 * s).card : ℝ) ≤ 5 ^ d := by
      exact_mod_cast hcount (col.foot x)
    calc _ ≤ (5 : ℝ) ^ d * (i ! * K n * (M n / s) ^ i) := by
            have := div_nonneg hMn hs0.le
            gcongr
      _ = 5 ^ d * (i ! * K n * M n ^ i) * s⁻¹ ^ i := by rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ 5 ^ d * (n ! * K n * M n ^ n) * (M n ^ i * s⁻¹ ^ i) := by
            have h7 : (0 : ℝ) ≤ s⁻¹ ^ i := by positivity
            have h8 : s⁻¹ ^ i ≤ M n ^ i * s⁻¹ ^ i :=
              le_mul_of_one_le_left h7 (one_le_pow₀ (hM1 n))
            exact mul_le_mul (by gcongr) h8 h7 (by positivity)
      _ ≤ E n ^ i * (M n ^ i * s⁻¹ ^ i) := by
            gcongr
      _ = (E n * M n / s) ^ i := by rw [div_eq_mul_inv, mul_pow, mul_pow]; ring
  -- the reciprocal of the sum
  have hId : ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun y => (S (col.foot y))⁻¹) x‖ ≤ Bi k k * s⁻¹ ^ k := by
    intro k
    have hSat : ContDiffAt ℝ ∞ (fun y => S (col.foot y)) x := hSs.contDiffAt (hopen.mem_nhds hx)
    have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := (Inv.inv : ℝ → ℝ))
      (f := fun y => S (col.foot y)) (n := k) (s := col.region) (t := Ioi (0 : ℝ)) (x := x) (N := ∞)
      (C := k !) (D := E k * M k / s) (contDiffOn_inv ℝ |>.mono fun y (hy : 0 < y) => hy.ne') hSs
      (mod_cast le_top) (uniqueDiffOn_Ioi _) hopen.uniqueDiffOn
      (fun y hy => one_pos.trans_le (hSf y hy)) hx
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (one_pos.trans_le (hSf x hx) : _)]
        exact (norm_iteratedFDeriv_inv_le i (hSf x hx)).trans (by exact_mod_cast Nat.factorial_le hi))
      (fun i hi1 hi => by
        rw [iteratedFDerivWithin_of_isOpen i hopen hx]
        exact hSd k i hi1 hi)
    rw [iteratedFDerivWithin_of_isOpen k hopen hx] at h
    refine h.trans (le_of_eq ?_)
    simp only [hBi]
    rw [div_eq_mul_inv, mul_pow]
    ring
  -- the quotient
  have hprod := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (A := ℝ) (N := ∞) (hψs a) hIs hopen.uniqueDiffOn
    hx (n := n) (mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hopen hx] at hprod
  have hfun : ((fun a x => ψ a x / S x) a ∘ col.foot)
      = fun y => ψ a (col.foot y) * (S (col.foot y))⁻¹ := by
    funext y
    exact div_eq_mul_inv _ _
  rw [hfun]
  refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i ≤ n := by
    have := Finset.mem_range.1 hi
    omega
  have hsplit : s ^ n = s ^ i * s ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hin]
  have hKi := hK0 i
  have hMi := zero_le_one.trans (hM1 i)
  have h1 : s ^ i * ‖iteratedFDeriv ℝ i (fun y => ψ a (col.foot y)) x‖ ≤ i ! * K i * M i ^ i := by
    refine (mul_le_mul_of_nonneg_left (hψd a i i le_rfl) (by positivity)).trans (le_of_eq ?_)
    rw [div_pow]
    field_simp
  have h2 : s ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) (fun y => (S (col.foot y))⁻¹) x‖
      ≤ Bi (n - i) (n - i) := by
    refine (mul_le_mul_of_nonneg_left (hId (n - i)) (by positivity)).trans (le_of_eq ?_)
    rw [inv_pow]
    field_simp
  calc s ^ n * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => ψ a (col.foot y)) x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y => (S (col.foot y))⁻¹) x‖)
      = (n.choose i : ℝ) * (s ^ i * ‖iteratedFDeriv ℝ i (fun y => ψ a (col.foot y)) x‖) *
          (s ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) (fun y => (S (col.foot y))⁻¹) x‖) := by
        rw [hsplit]
        ring
    _ ≤ (n.choose i : ℝ) * (i ! * K i * M i ^ i) * Bi (n - i) (n - i) := by
        gcongr

end BoundaryLayers
