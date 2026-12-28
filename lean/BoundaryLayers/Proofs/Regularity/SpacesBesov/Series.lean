/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesBesov.Power
import all BoundaryLayers.Proofs.Regularity.SpacesBesov.Power
import all BoundaryLayers.Proofs.Regularity.SpacesBesov.Lipschitz
import all BoundaryLayers.Proofs.Regularity.Cone.Differences
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Summation of the endpoint bounds in the proof of the regularity theorem. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers
namespace SpacesBesov

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem smooth_besov (p : ℝ≥0∞) (J : ℕ) (L s : ℝ) (hs : 0 < s) (hsJ : s ≤ J)
    {F : Point D → V} (hf : ContDiff ℝ ∞ F) {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ x, ‖F x‖ ≤ N) (hd : ∀ x, ‖iteratedFDeriv ℝ J F x‖ ≤ N)
    (hz : ∀ x, L ≤ ‖x‖ → F x = 0) :
    BesovBound s p J ((ballFactor D p L + ballFactor D p (L + J)) * N) F := by
  have hBL := ballFactor_nonneg D p L
  have hBJ := ballFactor_nonneg D p (L + J)
  refine ⟨hf.continuous.aestronglyMeasurable, (eLpNorm_supported p 0 hN
    hf.continuous.aestronglyMeasurable hb (fun x hx => hz x (by simpa using hx.le))).trans
    (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBJ) hN
  intro h hh
  rcases eq_or_ne h 0 with rfl | hne
  · rw [diff_zero_step F (by exact_mod_cast hs.trans_le hsJ), eLpNorm_zero]
    exact zero_le
  have hdiff x : ‖((fwdDiff h)^[J] F) x‖ ≤ N * ‖h‖ ^ s := by
    have H := Cone.diff_le (s := univ) J isOpen_univ convex_univ hf.contDiffOn (fun y _ => hd y)
      (mem_univ x) (mem_univ (x + (J : ℝ) • h))
    apply H.trans
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hne) hh hsJ) hN
  have hzero x (hx : L + J < ‖x - (0 : Point D)‖) : ((fwdDiff h)^[J] F) x = 0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    apply Finset.sum_eq_zero
    intro k hk
    have hkJ : k ≤ J := by simpa using hk
    have hxk : ‖(k • h : Point D)‖ ≤ J := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg k) hh).trans (by exact_mod_cast hkJ)
    have ht := norm_sub_le (x + k • h) (k • h)
    rw [add_sub_cancel_right] at ht
    rw [sub_zero] at hx
    rw [hz _ (by linarith), smul_zero]
  refine (eLpNorm_supported p 0 (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg h) _))
    (continuous_diff hf.continuous h J).aestronglyMeasurable hdiff hzero).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBL) hN)
    (Real.rpow_nonneg (norm_nonneg h) _)

omit [NormedSpace ℝ V] in
private theorem eLpNorm_hasSum_le {ι : Type} [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ι → Point D → V} {F : Point D → V} {N : ι → ℝ}
    (hf : ∀ i, Continuous (f i)) (hF : Continuous F)
    (hN : Summable N) (hN₀ : ∀ i, 0 ≤ N i)
    (hb : ∀ i, eLpNorm (f i) p volume ≤ ENNReal.ofReal (N i))
    (hs : ∀ x, HasSum (fun i => f i x) (F x)) :
    eLpNorm F p volume ≤ ENNReal.ofReal (∑' i, N i) := by
  obtain ⟨u, _, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  let g (n : ℕ) (x : Point D) := ∑ i ∈ u n, f i x
  have hg n : AEStronglyMeasurable (g n) volume :=
    (continuous_finsetSum _ (fun i _ => hf i)).aestronglyMeasurable
  have hnorm n : eLpNorm (g n) p volume ≤ ENNReal.ofReal (∑' i, N i) := by
    calc
      _ ≤ ∑ i ∈ u n, eLpNorm (f i) p volume := by
        rw [show g n = ∑ i ∈ u n, f i from funext fun x => (Finset.sum_apply _ _ _).symm]
        exact eLpNorm_sum_le hp
      _ ≤ ∑ i ∈ u n, ENNReal.ofReal (N i) := Finset.sum_le_sum (fun i _ => hb i)
      _ = ENNReal.ofReal (∑ i ∈ u n, N i) :=
        (ENNReal.ofReal_sum_of_nonneg (fun i _ => hN₀ i)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hN.sum_le_tsum _ (fun i _ => hN₀ i))
  have hlim x : Tendsto (fun n => g n x) atTop (𝓝 (F x)) := (hs x).comp hu
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hg F hF.aestronglyMeasurable
    (Eventually.of_forall hlim)).trans (liminf_le_of_frequently_le' (Frequently.of_forall hnorm))

omit [NormedSpace ℝ V] in
private theorem hasSum_diff {ι : Type} {f : ι → Point D → V} {F : Point D → V}
    (hs : ∀ x, HasSum (fun i => f i x) (F x)) (h : Point D) (j : ℕ) (x : Point D) :
    HasSum (fun i => ((fwdDiff h)^[j] (f i)) x) (((fwdDiff h)^[j] F) x) := by
  induction j generalizing x with
  | zero => exact hs x
  | succ j ih =>
    simpa only [Function.iterate_succ_apply', fwdDiff] using (ih (x + h)).sub (ih x)

end SpacesBesov

open SpacesBesov in
public theorem RegSpaceBesov.proof : RegSpaceBesov.Stmt := by
  intro D J L p hD hp hJ
  obtain ⟨K, hK, H⟩ := RegPowerBesov.proof D 1 J p hD le_rfl hp (by simpa using hJ)
  have hderiv j (hj : j ∈ Finset.range (J + 1)) := RegConeDerivatives.proof D j hD
  classical
  let d j := if hj : j ∈ Finset.range (J + 1) then (hderiv j hj).choose else 1
  have hdpos j : 0 < d j := by
    by_cases hj : j ∈ Finset.range (J + 1)
    · simpa only [d, dite_eq_left hj] using (hderiv j hj).choose_spec.1
    · simpa only [d, dite_eq_right hj] using (zero_lt_one : (0 : ℝ) < 1)
  let M : ℝ := 1 + ∑ j ∈ Finset.range (J + 1), d j
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hdpos j).le)
  have hdM j (hj : j ∈ Finset.range (J + 1)) : d j ≤ M :=
    (Finset.single_le_sum (f := d) (fun j _ => (hdpos j).le) hj).trans (by dsimp [M]; linarith)
  let P := ballFactor D p L + ballFactor D p (L + J)
  have hP : 0 ≤ P := add_nonneg (ballFactor_nonneg ..) (ballFactor_nonneg ..)
  refine ⟨1 + P + K * M, by positivity, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F hF
  let f i := cone (a i) (B i)
  let S := F - F₀
  let bsum i := ∑ j ∈ Finset.range (J + 1), b i j
  let csum := ∑ j ∈ Finset.range (J + 1), c j
  let N i := K * (M * bsum i)
  have hb i := Cone.profile_nonneg_of_dim hD (hF.profile i)
  have hc j : 0 ≤ c j := (norm_nonneg _).trans (hF.bound j 0)
  have hcs : 0 ≤ csum := Finset.sum_nonneg fun j _ => hc j
  have hbSum i : 0 ≤ bsum i := Finset.sum_nonneg fun j _ => hb i j
  have hN₀ i : 0 ≤ N i := mul_nonneg hK.le (mul_nonneg hM.le (hbSum i))
  have hbs : Summable bsum := summable_sum (s := Finset.range (J + 1)) (fun j _ => hF.summable j)
  have hNs : Summable N := (hbs.mul_left M).mul_left K
  have hsum : ∑' i, N i ≤ K * M * csum := by
    dsimp only [N, bsum, csum]
    rw [tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum (fun j _ => hF.summable j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => hF.sum_le j) hM.le) hK.le
  obtain ⟨Kl, _, Hl⟩ := RegConeDerivatives.proof D 0 hD
  have hcF i : Continuous (f i) :=
    (LipschitzWith.of_dist_le' (K := Kl * (b i 0 + b i 1)) fun x y => by
      simpa only [dist_eq_norm] using (Hl V (a i) (b i) (B i) (hF.profile i)).2.2 x y).continuous
  have hs x : HasSum (fun i => f i x) (S x) := hF.hasSum x
  have hcS : Continuous S := by
    have he : S = fun x => ∑' i, f i x := funext fun x => (hs x).tsum_eq.symm
    rw [he]
    exact continuous_tsum (u := fun i => b i 0) hcF (hF.summable 0)
      (fun i _ => cone_norm_uniform hD (hF.profile i))
  have hcone i : BesovBound (1 + D / p.toReal) p J (N i) (f i) := by
    refine Nat.cast_one (R := ℝ) ▸ H V (M * bsum i) (a i) (f i) (by simp [f, cone])
      (fun x hx => cone_zero_far (hF.profile i) hx) (Cone.cone_smooth _ (hF.profile i)) ?_
    intro j hj x hx
    have hj' : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have h := ((hderiv j hj').choose_spec.2 V (a i) (b i) (B i) (hF.profile i)).2.1 x hx
    change ‖iteratedFDeriv ℝ j (f i) x‖ ≤ _ at h
    have hbound : (∑ t ∈ Finset.range (j + 1), b i t) ≤ bsum i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun t _ _ => hb i t)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (norm_nonneg _) _))
    have he : (hderiv j hj').choose = d j := by simp only [d, dite_eq_left hj']
    rw [he]
    exact mul_le_mul (hdM j hj') hbound (Finset.sum_nonneg fun t _ => hb i t) hM.le
  have hS : BesovBound (1 + D / p.toReal) p J (∑' i, N i) S := by
    refine ⟨hcS.aestronglyMeasurable, eLpNorm_hasSum_le hp hcF hcS hNs hN₀
      (fun i => (hcone i).2.1) hs, ?_⟩
    intro h hh
    let r := ‖h‖ ^ (1 + (D : ℝ) / p.toReal)
    have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
    have hd := eLpNorm_hasSum_le hp (fun i => continuous_diff (hcF i) h J)
      (continuous_diff hcS h J) (hNs.mul_right r) (fun i => mul_nonneg (hN₀ i) hr)
      (fun i => (hcone i).2.2 h hh) (hasSum_diff hs h J)
    simpa only [tsum_mul_right, r] using hd
  have hselect (j : ℕ) (hj : j ≤ J) : c j ≤ csum :=
    Finset.single_le_sum (fun j _ => hc j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hbase : BesovBound (1 + D / p.toReal) p J (P * csum) F₀ :=
    smooth_besov p J L _ (by positivity) hJ.le hF.smooth hcs
      (fun x => (by simpa using hF.bound 0 x : ‖F₀ x‖ ≤ c 0).trans (hselect 0 (Nat.zero_le J)))
      (fun x => (hF.bound J x).trans (hselect J le_rfl)) hF.support
  have he : F = F₀ + S := by dsimp [S]; abel
  have ht : P * csum + (∑' i, N i) ≤ (1 + P + K * M) * csum := by
    calc
      _ ≤ P * csum + K * M * csum := add_le_add_right hsum _
      _ ≤ _ := by nlinarith
  refine ⟨he ▸ hbase.1.add hS.1, ?_, ?_⟩
  · calc
      eLpNorm F p volume ≤ eLpNorm F₀ p volume + eLpNorm S p volume :=
        he ▸ eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal (P * csum) + ENNReal.ofReal (∑' i, N i) := add_le_add hbase.2.1 hS.2.1
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hP hcs) (tsum_nonneg hN₀)]
        exact ENNReal.ofReal_le_ofReal ht
  · intro h hh
    rw [he, fwdDiff_iter_add]
    refine (eLpNorm_add_le hp).trans
      ((add_le_add (hbase.2.2 h hh) (hS.2.2 h hh)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (tsum_nonneg hN₀) (by positivity)), ← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (norm_nonneg _) _))

end BoundaryLayers
