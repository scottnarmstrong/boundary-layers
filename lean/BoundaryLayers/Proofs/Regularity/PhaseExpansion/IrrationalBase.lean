/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase
import all BoundaryLayers.Proofs.Regularity.KernelExpansion.Core
import BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm
import BoundaryLayers.Proofs.Regularity.Series.Poles
import Mathlib.Analysis.Normed.Group.Tannery

/-! Uniform normal differentiation of the cone series away from its poles. -/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.PhaseExpansionProof

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

abbrev NormalLinear (D : ℕ) (W : Type) [AddCommMonoid W] [Module ℝ W] :=
  Point (D + 1) →ₗ[ℝ] (Point (D + 1) → W)

def NormalRemainder (K : Point (D + 1) → Point (D + 1) → W) (n₀ : Point (D + 1))
    (L : NormalLinear D W) (s : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ n, ‖n‖ = 1 → ‖n - n₀‖ ≤ δ → ∀ y,
    ‖iteratedFDeriv ℝ s (fun t => K n t - K n₀ t - L (n - n₀) t) y‖ ≤ ε * ‖n - n₀‖

omit [NormedSpace ℝ W] [CompleteSpace W] in
private theorem uniform_term_limit {I : Type} {M : I → ℝ} (hM : Summable M)
    (hM₀ : ∀ i, 0 ≤ M i) {R : I → Point (D + 1) → Point (D + 1) → W}
    {n₀ : Point (D + 1)} {S : Set (Point (D + 1))}
    (hR : ∀ i n, n ∈ S → ∀ y, ‖R i n y‖ ≤ M i * ‖n - n₀‖)
    (hsmall : ∀ i, ∃ c δ : ℝ, 0 < δ ∧ ∀ n, n ∈ S → ‖n - n₀‖ ≤ δ → ∀ y,
      ‖R i n y‖ ≤ c * ‖n - n₀‖ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ n, n ∈ S → ‖n - n₀‖ ≤ δ → ∀ y,
      ‖∑' i, R i n y‖ ≤ ε * ‖n - n₀‖ := by
  let a (n : Point (D + 1)) (i : I) :=
    sSup (range fun y => ‖n - n₀‖⁻¹ * ‖R i n y‖)
  have ha_bound (n) (hn : n ∈ S) (i) : 0 ≤ a n i ∧ a n i ≤ M i := by
    have hb (y) : ‖n - n₀‖⁻¹ * ‖R i n y‖ ≤ M i := by
      by_cases hz : n - n₀ = 0
      · simpa [hz] using hM₀ i
      exact ((mul_le_mul_of_nonneg_left (hR i n hn y) (by positivity))).trans_eq (by
        rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one])
    have hba : BddAbove (range fun y => ‖n - n₀‖⁻¹ * ‖R i n y‖) :=
      ⟨M i, forall_mem_range.mpr hb⟩
    exact ⟨(by positivity : 0 ≤ ‖n - n₀‖⁻¹ * ‖R i n 0‖).trans (le_csSup hba (mem_range_self 0)),
      csSup_le (range_nonempty _) (forall_mem_range.mpr hb)⟩
  have hlim i : Tendsto (fun n => a n i) (𝓝[S] n₀) (𝓝 0) := by
    obtain ⟨c, δ, hδ, hc⟩ := hsmall i
    have hcz : Tendsto (fun n : Point (D + 1) => c * ‖n - n₀‖) (𝓝[S] n₀) (𝓝 0) := by
      have h : Continuous (fun n : Point (D + 1) => c * ‖n - n₀‖) := by fun_prop
      simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt (s := S) (x := n₀)
    apply squeeze_zero' ?_ ?_ hcz
    · filter_upwards [self_mem_nhdsWithin] with n hn using (ha_bound n hn i).1
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds n₀ hδ)] with n hn hd
      have hd' : ‖n - n₀‖ ≤ δ := (by simpa [Metric.mem_ball, dist_eq_norm] using hd : ‖n - n₀‖ < δ).le
      apply csSup_le (range_nonempty _)
      rintro _ ⟨y, rfl⟩
      by_cases hz : n - n₀ = 0
      · simp [hz]
      refine (mul_le_mul_of_nonneg_left (hc n hn hd' y) (by positivity)).trans_eq ?_
      field_simp [norm_ne_zero_iff.mpr hz]
  have ht := tendsto_tsum_of_dominated_convergence hM hlim
    (by
      filter_upwards [self_mem_nhdsWithin] with n hn i
      rw [Real.norm_of_nonneg (ha_bound n hn i).1]
      exact (ha_bound n hn i).2)
  simp only [tsum_zero] at ht
  intro ε hε
  have hev : ∀ᶠ n in 𝓝[S] n₀, ∑' i, a n i < ε := by simpa using ht.eventually_lt_const hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ / 2, by positivity, fun n hn hd y => ?_⟩
  by_cases hz : n - n₀ = 0
  · have he (i) : R i n y = 0 := by
      simpa [hz, norm_le_zero_iff] using hR i n hn y
    simp [he, hz]
  have hb (i) : ‖R i n y‖ ≤ a n i * ‖n - n₀‖ := by
    have hm (z) : ‖n - n₀‖⁻¹ * ‖R i n z‖ ≤ M i := by
      exact (mul_le_mul_of_nonneg_left (hR i n hn z) (by positivity)).trans_eq (by
        rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one])
    have h := le_csSup (⟨M i, forall_mem_range.mpr hm⟩ : BddAbove
      (range fun y => ‖n - n₀‖⁻¹ * ‖R i n y‖)) (mem_range_self y)
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp (by rwa [div_eq_inv_mul])
  have has : Summable (a n) := hM.of_norm_bounded fun i => by
    rw [Real.norm_of_nonneg (ha_bound n hn i).1]
    exact (ha_bound n hn i).2
  have hne : ∑' i, a n i < ε :=
    hnear ⟨(by rw [Metric.mem_ball, dist_eq_norm]; linarith), hn⟩
  exact (tsum_of_norm_bounded (has.mul_right ‖n - n₀‖).hasSum hb).trans
    (by rw [tsum_mul_right]; gcongr)

omit [CompleteSpace W] in
private theorem normal_taylor {F : Point (D + 1) → W} {U : Set (Point (D + 1))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (n₀ n : Point (D + 1)) {M : ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, n₀ + t • (n - n₀) ∈ U)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 F (n₀ + t • (n - n₀))‖ ≤ M) :
    ‖F n - F n₀ - fderiv ℝ F n₀ (n - n₀)‖ ≤ M * ‖n - n₀‖ ^ 2 := by
  have h := KernelExpansion.taylor_segment hU hF n₀ (n - n₀) hseg 1 hb
  simpa only [add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, ← sub_sub] using h

private theorem segment_norm (n₀ n : Point (D + 1)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖n₀ + t • (n - n₀) - n₀‖ ≤ ‖n - n₀‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

omit [CompleteSpace W] in
private theorem irrational_cones (hD : 1 ≤ D) {C e K₀ B K} (he : IsFrame e)
    (hK : KernelSeries (D := D) (W := W) C e K₀ B K)
    {n₀ : Point (D + 1)} (hn₀ : ‖n₀‖ = 1)
    (hirr : ∀ k, PrimitiveVector k → n₀ ≠ direction k) :
    let I := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
    let F (k : I) (n y : Point (D + 1)) := KernelExpansion.term (direction k.1) (e k.1) (B k.1) (n, y)
    let A (k : I) (y : Point (D + 1)) := fderiv ℝ (fun n => F k n y) n₀
    let R (k : I) (n y : Point (D + 1)) := F k n y - F k n₀ y - A k y (n - n₀)
    ∃ M : I → ℝ, (∀ k, 0 ≤ M k) ∧ Summable M ∧
      (∀ k y, ‖A k y‖ ≤ M k) ∧
      (∀ k n, ‖n‖ = 1 → ∀ y, ‖R k n y‖ ≤ M k * ‖n - n₀‖) ∧
      ∀ k, ∃ c δ : ℝ, 0 < δ ∧ ∀ n, ‖n‖ = 1 → ‖n - n₀‖ ≤ δ →
        ∀ y, ‖R k n y‖ ≤ c * ‖n - n₀‖ ^ 2 := by
  intro I F A R
  let N := D + 1 + 2
  let b (k : I) (j : ℕ) := |C j N| * KernelExpansion.major D k.1
  have hb (k : I) : KernelExpansion.Profile (B k.1) (b k) :=
    ⟨hK.profile _ k.2, fun j z hz => (hK.profile_bound _ k.2 j N z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)), hK.support _ k.2⟩
  obtain ⟨C₁, hC₁, hbound₁⟩ := KernelExpansion.term_normal_bound D 1 hD le_rfl
  obtain ⟨C₂, _, hbound₂⟩ := KernelExpansion.term_normal_bound D 2 hD (by decide)
  obtain ⟨C₃, hC₃, hlip⟩ := KernelExpansion.term_lipschitz D hD
  let ρ (k : I) := min 1 ‖n₀ - direction k.1‖
  have hρ (k : I) : 0 < ρ k := lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hirr _ k.2)))
  have hg (k : I) (n y : Point (D + 1)) (hn : ‖n - n₀‖ ≤ ρ k / 4) :=
    KernelExpansion.near_good (Series.norm_direction k.2) (he k.1) (y := y) hn₀ (hρ k)
      (min_le_left _ _) (min_le_right _ _) hn
  have hA (k : I) (y : Point (D + 1)) : ‖A k y‖ ≤ C₁ * (b k 0 + b k 1) := by
    have h := hg k n₀ y (by rw [sub_self, norm_zero]; positivity)
    simpa only [A, F, norm_iteratedFDeriv_one, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.reduceSub, pow_zero, inv_one, mul_one] using
      hbound₁ W _ _ _ _ (Series.norm_direction k.2) (he k.1) (hb k)
        n₀ y h.1 (ρ k / 4) (div_pos (hρ k) (by norm_num)) h.2
  let M (k : I) := (C₁ + C₃) * (b k 0 + b k 1)
  have hM₀ (k : I) : 0 ≤ M k := by dsimp [M, b, KernelExpansion.major]; positivity
  have hM : Summable M := by
    have hsum (j : ℕ) : Summable fun k : I => b k j :=
      (KernelExpansion.major_summable_all D).mul_left _
    exact ((hsum 0).add (hsum 1)).mul_left _
  have hAM (k : I) (y : Point (D + 1)) : ‖A k y‖ ≤ M k :=
    (hA k y).trans (by
      dsimp [M, b, KernelExpansion.major]
      gcongr
      exact le_add_of_nonneg_right hC₃)
  have hR (k : I) (n : Point (D + 1)) (hn : ‖n‖ = 1) (y : Point (D + 1)) :
      ‖R k n y‖ ≤ M k * ‖n - n₀‖ := by
    refine (norm_sub_le _ _).trans ((add_le_add
      (hlip W _ _ _ _ (Series.norm_direction k.2) (he k.1) (hb k) n n₀ y hn hn₀)
      ((A k y).le_of_opNorm_le (hA k y) _)).trans_eq ?_)
    dsimp [M]
    ring
  have hsmall (k : I) : ∃ c δ : ℝ, 0 < δ ∧ ∀ n : Point (D + 1), ‖n‖ = 1 →
      ‖n - n₀‖ ≤ δ → ∀ y, ‖R k n y‖ ≤ c * ‖n - n₀‖ ^ 2 := by
    refine ⟨C₂ * (∑ j ∈ Finset.range 3, b k j) * (ρ k / 4)⁻¹, ρ k / 4, div_pos (hρ k) (by norm_num),
      fun n _ hd y => ?_⟩
    let U := (fun z : Point (D + 1) => (z, y)) ⁻¹' KernelExpansion.good (direction k.1) (e k.1)
    have hU : IsOpen U := KernelExpansion.isOpen_good.preimage (by fun_prop)
    have hF : ContDiffOn ℝ ∞ (fun z => F k z y) U :=
      (KernelExpansion.term_smooth (Series.norm_direction k.2) (he k.1) (hb k)).comp
        (by fun_prop) (mapsTo_preimage _ _)
    exact normal_taylor hU hF n₀ n (fun t ht => (hg k _ y ((segment_norm n₀ n t ht).trans hd)).1)
      (fun t ht => by
        have h := hg k _ y ((segment_norm n₀ n t ht).trans hd)
        simpa only [Nat.reduceSub, pow_one] using
          hbound₂ W _ _ _ _ (Series.norm_direction k.2) (he k.1) (hb k)
            _ y h.1 (ρ k / 4) (div_pos (hρ k) (by norm_num)) h.2)
  exact ⟨M, hM₀, hM, hAM, hR, hsmall⟩

omit [CompleteSpace W] in
private theorem smooth_normal_taylor {C : ℕ → ℕ → ℝ}
    {K₀ : Point (D + 1) × Point (D + 1) → W}
    (hsm : ContDiffOn ℝ ∞ K₀ (shell (D + 1) ×ˢ univ))
    (hb : ∀ j, ∀ z ∈ shell (D + 1) ×ˢ univ, ‖iteratedFDeriv ℝ j K₀ z‖ ≤ C j 0)
    {n₀ n : Point (D + 1)} (hn₀ : ‖n₀‖ = 1) (hd : ‖n - n₀‖ ≤ 1 / 4) (y : Point (D + 1)) :
    ‖K₀ (n, y) - K₀ (n₀, y) - fderiv ℝ (fun n => K₀ (n, y)) n₀ (n - n₀)‖ ≤
      |C 2 0| * ‖n - n₀‖ ^ 2 := by
  have hbase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : n₀ + t • (n - n₀) ∈ shell (D + 1) := by
    have h := abs_norm_sub_norm_le (n₀ + t • (n - n₀)) n₀
    rw [hn₀] at h
    have := abs_le.mp (h.trans ((segment_norm n₀ n t ht).trans hd))
    change 1 / 2 < ‖n₀ + t • (n - n₀)‖ ∧ ‖n₀ + t • (n - n₀)‖ < 2
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hS : IsOpen (shell (D + 1)) := Series.isOpen_shell _
  have hK₀ : ContDiffOn ℝ ∞ (fun x => K₀ (x, y)) (shell (D + 1)) :=
    hsm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx => ⟨hx, mem_univ y⟩)
  have hb₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ 2 (fun x => K₀ (x, y)) (n₀ + t • (n - n₀))‖ ≤ |C 2 0| := by
    let x := n₀ + t • (n - n₀)
    have hmem : (x, y) ∈ shell (D + 1) ×ˢ (univ : Set (Point (D + 1))) :=
      ⟨hbase t ht, mem_univ y⟩
    have hslice := KernelExpansion.slice_norm (F := K₀) (hS.prod isOpen_univ) hsm x y hmem 2
    exact hslice.trans ((hb 2 (x, y) hmem).trans (le_abs_self (C 2 0)))
  exact normal_taylor hS hK₀ n₀ n hbase hb₂

private theorem unprojected_normal (hD : 1 ≤ D) {C e K₀ B K} (he : IsFrame e)
    (hK : KernelSeries (D := D) (W := W) C e K₀ B K)
    {n₀ : Point (D + 1)} (hn₀ : ‖n₀‖ = 1)
    (hirr : ∀ k, PrimitiveVector k → n₀ ≠ direction k) :
    ∃ A : Point (D + 1) → Point (D + 1) →L[ℝ] W, ∃ Q : ℝ,
      (∀ y, ‖A y‖ ≤ Q) ∧ (∀ j y, A (y + lattice j) = A y) ∧
      NormalRemainder K n₀ (LinearMap.pi fun y => (A y).toLinearMap) 0 := by
  let I := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
  let F (k : I) (n y : Point (D + 1)) := KernelExpansion.term (direction k.1) (e k.1) (B k.1) (n, y)
  let A (k : I) (y : Point (D + 1)) := fderiv ℝ (fun n => F k n y) n₀
  let R (k : I) (n y : Point (D + 1)) := F k n y - F k n₀ y - A k y (n - n₀)
  obtain ⟨M, hM₀, hM, hA, hR, hsmall⟩ := irrational_cones hD he hK hn₀ hirr
  have hAs (y : Point (D + 1)) : Summable fun k => A k y := hM.of_norm_bounded (fun k => hA k y)
  have hrem := uniform_term_limit hM hM₀ (S := {n | ‖n‖ = 1}) hR hsmall
  let A₀ (y : Point (D + 1)) := fderiv ℝ (fun n => K₀ (n, y)) n₀
  let Ap (y : Point (D + 1)) := A₀ y + ∑' k, A k y
  let L : NormalLinear D W := LinearMap.pi fun y => (Ap y).toLinearMap
  have hA₀ (y : Point (D + 1)) : ‖A₀ y‖ ≤ |C 1 0| := by
    dsimp only [A₀]
    rw [← norm_iteratedFDeriv_one]
    exact (KernelExpansion.slice_norm ((Series.isOpen_shell _).prod isOpen_univ) hK.smooth
      n₀ y ⟨by norm_num [shell, hn₀], mem_univ y⟩ 1).trans
        ((hK.bound 1 _ ⟨by norm_num [shell, hn₀], mem_univ y⟩).trans (le_abs_self _))
  let Q := |C 1 0| + ∑' k, M k
  have hAp (y : Point (D + 1)) : ‖Ap y‖ ≤ Q :=
    (norm_add_le _ _).trans (add_le_add (hA₀ y) (tsum_of_norm_bounded hM.hasSum (fun k => hA k y)))
  have hpy (y : Point (D + 1)) (j : Fin (D + 1) → ℤ) : Ap (y + lattice j) = Ap y := by
    have h0 : (fun x => K₀ (x, y + lattice j)) = fun x => K₀ (x, y) :=
      funext fun x => hK.periodic x y j
    have h1 (k : I) : (fun x => F k x (y + lattice j)) = fun x => F k x y := by
      funext x
      simp only [F, KernelExpansion.term, capCone, cone]
      split_ifs
      · exact congrArg (_ • ·) (hK.profile_periodic _ _ y j)
      · rfl
    change fderiv ℝ (fun x => K₀ (x, y + lattice j)) n₀ + ∑' k, A k (y + lattice j) = _
    rw [h0]
    exact congrArg (_ + ·) (tsum_congr fun k => congrArg (fun f => fderiv ℝ f n₀) (h1 k))
  refine ⟨Ap, Q, hAp, fun j y => hpy y j, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hrem (ε / 2) (by positivity)
  let δ' := min δ (min (1 / 4) (ε / (2 * (|C 2 0| + 1))))
  refine ⟨δ', lt_min hδ (lt_min (by norm_num) (by positivity)), fun n hn hd y => ?_⟩
  have hd₁ : ‖n - n₀‖ ≤ 1 / 4 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htay := smooth_normal_taylor hK.smooth hK.bound hn₀ hd₁ y
  have hs (n : Point (D + 1)) (hn : ‖n‖ = 1) :
      HasSum (fun k => F k n y) (K n y - K₀ (n, y)) := hK.hasSum n hn y
  have ha := (ContinuousLinearMap.apply ℝ W (n - n₀)).hasSum (hAs y).hasSum
  have hRs := (((hs n hn).sub (hs n₀ hn₀)).sub ha).tsum_eq
  have heq : K n y - K n₀ y - L (n - n₀) y =
      (K₀ (n, y) - K₀ (n₀, y) - A₀ y (n - n₀)) + ∑' k, R k n y := by
    rw [show (∑' k, R k n y) = _ from hRs]
    change _ - _ - (A₀ y (n - n₀) + (∑' k, A k y) (n - n₀)) = _
    abel
  change ‖iteratedFDeriv ℝ 0 (fun y => K n y - K n₀ y - L (n - n₀) y) y‖ ≤ _
  rw [norm_iteratedFDeriv_zero, heq]
  refine (norm_add_le _ _).trans ((add_le_add htay (hδ' n hn (hd.trans (min_le_left _ _)) y)).trans ?_)
  have hsmall' : ‖n - n₀‖ * (2 * (|C 2 0| + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (hd.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hx : |C 2 0| * ‖n - n₀‖ ≤ ε / 2 := by nlinarith [norm_nonneg (n - n₀)]
  nlinarith [mul_le_mul_of_nonneg_right hx (norm_nonneg (n - n₀))]

private theorem normal_base (hD : 1 ≤ D) {C e K₀ B K} (he : IsFrame e)
    (hK : KernelSeries (D := D) (W := W) C e K₀ B K)
    {n₀ : Point (D + 1)} (hn₀ : ‖n₀‖ = 1)
    (hirr : ∀ k, PrimitiveVector k → n₀ ≠ direction k) :
    ∃ L : NormalLinear D W, L n₀ = 0 ∧ (∀ w, Periodic (L w)) ∧ NormalRemainder K n₀ L 0 := by
  obtain ⟨A, Q, hA, hp, hrem⟩ := unprojected_normal hD he hK hn₀ hirr
  let p : Point (D + 1) →L[ℝ] Point (D + 1) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ n₀).smulRight n₀
  have hproj (w : Point (D + 1)) : p w = w - inner ℝ n₀ w • n₀ := rfl
  let L : NormalLinear D W := LinearMap.pi fun y => ((A y).comp p).toLinearMap
  refine ⟨L, ?_, fun w y j => congrArg (fun a : Point (D + 1) →L[ℝ] W => a (p w)) (hp j y), ?_⟩
  · funext y
    change A y (p n₀) = 0
    rw [hproj, real_inner_self_eq_norm_sq, hn₀, one_pow, one_smul, sub_self, map_zero]
  intro ε hε
  have hQ : 0 ≤ Q := (norm_nonneg (A 0)).trans (hA 0)
  obtain ⟨δ, hδ, hδ'⟩ := hrem (ε / 2) (by positivity)
  refine ⟨min δ (ε / (Q + 1)), lt_min hδ (by positivity), fun n hn hd y => ?_⟩
  have ha := hδ' n hn (hd.trans (min_le_left _ _)) y
  rw [norm_iteratedFDeriv_zero] at ha ⊢
  change ‖K n y - K n₀ y - A y (p (n - n₀))‖ ≤ _
  rw [hproj, map_sub, map_smul, sub_sub_eq_add_sub, add_sub_right_comm]
  have hinner : |inner ℝ n₀ (n - n₀)| = ‖n - n₀‖ ^ 2 / 2 := by
    have hi := norm_sub_sq_real n n₀
    rw [hn, hn₀, real_inner_comm n₀ n] at hi
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hn₀, one_pow,
      abs_of_nonpos (by nlinarith [sq_nonneg ‖n - n₀‖])]
    linarith
  have hpErr : ‖inner ℝ n₀ (n - n₀) • A y n₀‖ ≤ ε / 2 * ‖n - n₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, hinner]
    have hh := (A y).le_of_opNorm_le (hA y) n₀
    rw [hn₀, mul_one] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    have hd' := (le_div_iff₀ (by positivity : 0 < Q + 1)).mp (hd.trans (min_le_right _ _))
    have haux : ‖n - n₀‖ * Q ≤ ε := by linarith [norm_nonneg (n - n₀)]
    nlinarith [mul_le_mul_of_nonneg_right haux (norm_nonneg (n - n₀))]
  refine (norm_add_le _ _).trans ((add_le_add ha hpErr).trans_eq ?_)
  ring

end BoundaryLayers.PhaseExpansionProof
