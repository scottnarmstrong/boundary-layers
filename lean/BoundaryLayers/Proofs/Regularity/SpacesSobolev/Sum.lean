/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Series in `W^{k + θ, p}`: the weak derivatives are summed in `L^p`, and Minkowski's inequality for countable sums
gives the Gagliardo seminorm. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

namespace SpacesSobolev

/-- Minkowski's inequality for a countable sum of nonnegative functions. -/
private theorem lintegral_tsum_rpow_le {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α} {p : ℝ}
    (hp : 1 ≤ p) (f : ι → α → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ) :
    (∫⁻ x, (∑' i, f i x) ^ p ∂μ) ^ (1 / p) ≤ ∑' i, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hfin : ∀ s : Finset ι, (∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum : AEMeasurable (fun x => ∑ i ∈ s, f i x) μ := Finset.aemeasurable_fun_sum s fun i _ => hf i
      exact (ENNReal.lintegral_Lp_add_le (hf a) hsum hp).trans (add_le_add le_rfl ih)
  set T := ∑' i, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) with hT
  have hmono : ∀ s : Finset ι, ∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ ≤ T ^ p := by
    intro s
    have h := ENNReal.rpow_le_rpow ((hfin s).trans (ENNReal.sum_le_tsum s)) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
  have hsup : ∀ x, (∑' i, f i x) ^ p = ⨆ s : Finset ι, (∑ i ∈ s, f i x) ^ p := by
    intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    exact (ENNReal.orderIsoRpow p hp0).map_iSup _
  have h : ∫⁻ x, (∑' i, f i x) ^ p ∂μ ≤ T ^ p := by
    simp_rw [hsup]
    rw [lintegral_iSup_directed]
    · exact iSup_le hmono
    · exact fun s => (Finset.aemeasurable_fun_sum s fun i _ => hf i).pow_const p
    · intro s t
      refine ⟨s ∪ t, fun x => ?_, fun x => ?_⟩
      · exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset Finset.subset_union_left) hp0.le
      · exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset Finset.subset_union_right) hp0.le
  have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.2 hp0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h'

private theorem eLpNorm_eq_root {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {p : ℝ}
    (hp : 1 ≤ p) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le]

/-- A series of functions with summable `L^p` norms converges absolutely almost everywhere. -/
private theorem series_lp {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [CompleteSpace E] [Countable ι]
    {μ : Measure α} {p : ℝ} (hp : 1 ≤ p) (g : ι → α → E) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hfin : ∑' i, eLpNorm (g i) (ENNReal.ofReal p) μ ≠ ⊤) :
    (∀ᵐ x ∂μ, Summable fun i => g i x) ∧ AEStronglyMeasurable (fun x => ∑' i, g i x) μ ∧
      eLpNorm (fun x => ∑' i, g i x) (ENNReal.ofReal p) μ ≤ ∑' i, eLpNorm (g i) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hle : (∫⁻ x, (∑' i, ‖g i x‖ₑ) ^ p ∂μ) ^ (1 / p) ≤ ∑' i, eLpNorm (g i) (ENNReal.ofReal p) μ := by
    refine (lintegral_tsum_rpow_le hp (fun i x => ‖g i x‖ₑ) fun i => (hg i).enorm).trans_eq ?_
    exact tsum_congr fun i => (eLpNorm_eq_root hp (hg i)).symm
  have hmeas : AEMeasurable (fun x => ∑' i, ‖g i x‖ₑ) μ := AEMeasurable.tsum fun i => (hg i).enorm
  have hint : ∫⁻ x, (∑' i, ‖g i x‖ₑ) ^ p ∂μ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0), top_le_iff] at hle
    exact hfin hle
  have hsum : ∀ᵐ x ∂μ, Summable fun i => g i x := by
    filter_upwards [ae_lt_top' (hmeas.pow_const p) hint] with x hx
    have h1 : ∑' i, ‖g i x‖ₑ ≠ ⊤ := by
      intro h
      rw [h, ENNReal.top_rpow_of_pos hp0] at hx
      exact lt_irrefl _ hx
    exact Summable.of_norm (tsum_enorm_ne_top_iff_summable_norm.1 h1)
  have hm : AEStronglyMeasurable (fun x => ∑' i, g i x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset ι)))
      (f := fun s x => ∑ i ∈ s, g i x) (fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hg i) ?_
    filter_upwards [hsum] with x hx using hx.hasSum
  refine ⟨hsum, hm, ?_⟩
  rw [eLpNorm_eq_root hp hm]
  refine le_trans ?_ hle
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (one_div_nonneg.2 hp0.le)
  exact ENNReal.rpow_le_rpow (enorm_tsum_le_tsum_enorm) hp0.le

/-- A series with summable `L^p` norms may be integrated term by term against a test function. -/
private theorem integral_series {α E ι : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Countable ι] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {p : ℝ} (hp : 1 ≤ p) (g : ι → α → E) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hfin : ∑' i, eLpNorm (g i) (ENNReal.ofReal p) μ ≠ ⊤) (ψ : α → ℝ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x • ∑' i, g i x ∂μ = ∑' i, ∫ x, ψ x • g i x ∂μ := by
  have hsum := (series_lp hp g hg hfin).1
  set K := tsupport ψ with hK
  have hKm : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hKfin : μ K < ⊤ := hψc.measure_lt_top
  obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  set c : ℝ≥0∞ := (μ.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) with hc
  have hc' : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (by simpa using hKfin.ne)
    have hp0 : 0 < p := by linarith
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, sub_nonneg, div_one]
    exact (div_le_one hp0).2 hp
  have hterm : ∀ i, ∫⁻ x, ‖ψ x • g i x‖ₑ ∂μ ≤ ENNReal.ofReal M * c * eLpNorm (g i) (ENNReal.ofReal p) μ := by
    intro i
    have h1 : ∫⁻ x, ‖ψ x • g i x‖ₑ ∂μ ≤ ∫⁻ x in K, ENNReal.ofReal M * ‖g i x‖ₑ ∂μ := by
      rw [← lintegral_indicator hKm]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, enorm_smul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM x)
      · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    have h2 : ∫⁻ x in K, ‖g i x‖ₑ ∂μ ≤ c * eLpNorm (g i) (ENNReal.ofReal p) μ := by
      rw [← eLpNorm_one_eq_lintegral_enorm (hg i).restrict, mul_comm]
      exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 (hg i).restrict).trans
        (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_right h2 _)
  have htot : ∑' i, ∫⁻ x, ‖ψ x • g i x‖ₑ ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hfin
  have h : ∫ x, ∑' i, ψ x • g i x ∂μ = ∑' i, ∫ x, ψ x • g i x ∂μ :=
    integral_tsum (fun i => (hψ.aestronglyMeasurable).smul (hg i)) htot
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hsum] with x hx using (hx.tsum_const_smul (ψ x)).symm

private theorem locallyIntegrable_eval {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Point D → Point D [×0]→L[ℝ] V} (hG : LocallyIntegrable G volume) :
    LocallyIntegrable (fun x => G x 0) volume :=
  hG.mono ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Point D) V 0).continuous.comp_aestronglyMeasurable
    hG.aestronglyMeasurable) (Eventually.of_forall fun x => (G x).le_opNorm 0 |>.trans_eq (by simp))

/-- The sum of a series of Sobolev functions. -/
private theorem sum_sobolev {D k : ℕ} {θ p : ℝ} {ι V : Type} [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (N : ι → ℝ) (F : ι → Point D → V) (S : Point D → V) (hp : 1 ≤ p)
    (hF : ∀ i, 0 ≤ N i ∧ SobolevBound k θ p (N i) (F i)) (hN : Summable N)
    (hS : ∀ x, HasSum (fun i => F i x) (S x)) : SobolevBound k θ p (∑' i, N i) S := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hN0 : ∀ i, 0 ≤ N i := fun i => (hF i).1
  have hT0 : 0 ≤ ∑' i, N i := tsum_nonneg hN0
  have hTs : ∑' i, ENNReal.ofReal (N i) = ENNReal.ofReal (∑' i, N i) :=
    (ENNReal.ofReal_tsum_of_nonneg hN0 hN).symm
  choose G hG hGag using fun i => (hF i).2
  -- strongly measurable representatives of the weak derivatives
  have haem : ∀ i j, j ≤ k → AEStronglyMeasurable (G i j) volume := fun i j hj =>
    ((hG i j hj).1.2.1).aestronglyMeasurable
  have hex : ∀ i j, ∃ g : Point D → Point D [×j]→L[ℝ] V, StronglyMeasurable g ∧ (j ≤ k → G i j =ᵐ[volume] g) := by
    intro i j
    by_cases hj : j ≤ k
    · exact ⟨(haem i j hj).mk _, (haem i j hj).stronglyMeasurable_mk, fun _ => (haem i j hj).ae_eq_mk⟩
    · exact ⟨fun _ => 0, stronglyMeasurable_const, fun h => absurd h hj⟩
  choose g hgm hge using hex
  have hgN : ∀ i j, j ≤ k → eLpNorm (g i j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (N i) := fun i j hj => by
    rw [← eLpNorm_congr_ae (hge i j hj)]
    exact (hG i j hj).2
  have hfin : ∀ j, j ≤ k → ∑' i, eLpNorm (g i j) (ENNReal.ofReal p) volume ≠ ⊤ := fun j hj =>
    ne_top_of_le_ne_top (hTs ▸ ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun i => hgN i j hj)
  have hser := fun j (hj : j ≤ k) => series_lp hp (fun i => g i j) (fun i => (hgm i j).aestronglyMeasurable)
    (hfin j hj)
  set H : (j : ℕ) → Point D → Point D [×j]→L[ℝ] V := fun j x => ∑' i, g i j x with hH
  have hHN : ∀ j, j ≤ k → eLpNorm (H j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (∑' i, N i) := fun j hj =>
    (hser j hj).2.2.trans (hTs ▸ ENNReal.tsum_le_tsum fun i => hgN i j hj)
  have hHloc : ∀ j, j ≤ k → LocallyIntegrable (H j) volume := fun j hj =>
    MemLp.locallyIntegrable ((hHN j hj).trans_lt ENNReal.ofReal_lt_top) hp1
  -- the terms are their weak derivatives of order zero
  have h0 : ∀ i, F i =ᵐ[volume] fun x => g i 0 x 0 := by
    intro i
    have hw := (hG i 0 (Nat.zero_le _)).1
    have hloc : LocallyIntegrable (fun x => G i 0 x 0) volume := locallyIntegrable_eval hw.2.1
    have h1 : F i =ᵐ[volume] fun x => G i 0 x 0 := by
      refine ae_eq_of_integral_contDiff_smul_eq hw.1 hloc fun φ hφ hφc => ?_
      have := hw.2.2 φ hφ hφc 0
      simpa using this
    filter_upwards [h1, hge i 0 (Nat.zero_le _)] with x hx hx'
    rw [hx, hx']
  have hSH : S =ᵐ[volume] fun x => H 0 x 0 := by
    filter_upwards [ae_all_iff.2 h0, (hser 0 (Nat.zero_le _)).1] with x hx hs
    have h1 : (∑' i, g i 0 x) 0 = ∑' i, g i 0 x 0 :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Point D) V 0).map_tsum hs
    rw [hH]
    dsimp only
    rw [h1, ← (hS x).tsum_eq]
    exact tsum_congr hx
  have hSloc : LocallyIntegrable S volume := by
    refine LocallyIntegrable.congr ?_ hSH.symm
    exact locallyIntegrable_eval (hHloc 0 (Nat.zero_le _))
  refine ⟨H, fun j hj => ⟨⟨hSloc, hHloc j hj, fun φ hφ hφc v => ?_⟩, hHN j hj⟩, fun hθ => ?_⟩
  · -- the weak derivative
    set ψ : Point D → ℝ := fun x => iteratedFDeriv ℝ j φ x v with hψ
    have hψcont : Continuous ψ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point D) ℝ v).continuous.comp
        (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    have hψc : HasCompactSupport ψ :=
      (hφc.iteratedFDeriv j).comp_left (g := fun T : Point D [×j]→L[ℝ] ℝ => T v) rfl
    have hF0 : ∀ i, eLpNorm (fun x => g i 0 x 0) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (N i) := by
      intro i
      refine le_trans (eLpNorm_mono
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Point D) V 0).continuous.comp_aestronglyMeasurable
          (hgm i 0).aestronglyMeasurable) fun x => ?_) (hgN i 0 (Nat.zero_le _))
      exact ((g i 0 x).le_opNorm 0).trans_eq (by simp)
    have hF0m : ∀ i, AEStronglyMeasurable (F i) volume := fun i => (hF i).2.choose_spec.1 0 (Nat.zero_le _)
      |>.1.1.aestronglyMeasurable
    have hF0fin : ∑' i, eLpNorm (F i) (ENNReal.ofReal p) volume ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hTs ▸ ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun i => ?_)
      rw [eLpNorm_congr_ae (h0 i)]
      exact hF0 i
    have hSsum : S = fun x => ∑' i, F i x := funext fun x => (hS x).tsum_eq.symm
    have h1 : ∫ x, ψ x • S x = ∑' i, ∫ x, ψ x • F i x := by
      rw [hSsum]
      exact integral_series hp F hF0m hF0fin ψ hψcont hψc
    -- evaluation at `v`
    set ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point D) V v with hev
    have hevm : ∀ i, AEStronglyMeasurable (fun x => g i j x v) volume := fun i =>
      ev.continuous.comp_aestronglyMeasurable (hgm i j).aestronglyMeasurable
    have hevfin : ∑' i, eLpNorm (fun x => g i j x v) (ENNReal.ofReal p) volume ≠ ⊤ := by
      have hb : ∀ i, eLpNorm (fun x => g i j x v) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (∏ l, ‖v l‖) * ENNReal.ofReal (N i) := by
        intro i
        refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := g i j) (c := ∏ l, ‖v l‖) (hevm i)
          (Eventually.of_forall fun x => ?_) _) (mul_le_mul_right (hgN i j hj) _)
        rw [mul_comm]
        exact (g i j x).le_opNorm v
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
      rw [ENNReal.tsum_mul_left, hTs]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h2 : ∫ x, φ x • H j x v = ∑' i, ∫ x, φ x • g i j x v := by
      rw [← integral_series hp (fun i x => g i j x v) hevm hevfin φ hφ.continuous hφc]
      refine integral_congr_ae ?_
      filter_upwards [(hser j hj).1] with x hx
      rw [show H j x v = ∑' i, g i j x v from ev.map_tsum hx]
    have h3 : ∀ i, ∫ x, ψ x • F i x = (-1 : ℝ) ^ j • ∫ x, φ x • g i j x v := by
      intro i
      rw [(hG i j hj).1.2.2 φ hφ hφc v]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hge i j hj] with x hx
      rw [hx]
    change ∫ x, ψ x • S x = (-1 : ℝ) ^ j • ∫ x, φ x • H j x v
    rw [h1, h2, tsum_congr h3, tsum_const_smul'']
  · -- the Gagliardo seminorm
    set w : Point D → ℝ≥0∞ := fun h => ENNReal.ofReal (‖h‖ ^ (-(D + θ * p))) with hw
    have hwm : Measurable w := (measurable_norm.pow_const _).ennreal_ofReal
    set q : ι → Point D → ℝ≥0∞ := fun i h =>
      eLpNorm (fun x => g i k (x + h) - g i k x) (ENNReal.ofReal p) volume with hq
    have hdm : ∀ i h, AEStronglyMeasurable (fun x => g i k (x + h) - g i k x) volume := fun i h =>
      (((hgm i k).comp_measurable (measurable_add_const h)).sub (hgm i k)).aestronglyMeasurable
    have hqm : ∀ i, Measurable (q i) := by
      intro i
      have : q i = fun h => (∫⁻ x, ‖g i k (x + h) - g i k x‖ₑ ^ p) ^ (1 / p) :=
        funext fun h => eLpNorm_eq_root hp (hdm i h)
      rw [this]
      refine Measurable.pow_const ?_ _
      refine Measurable.lintegral_prod_right' (f := fun z : Point D × Point D =>
        ‖g i k (z.2 + z.1) - g i k z.2‖ₑ ^ p) ?_
      exact ((((hgm i k).comp_measurable (measurable_snd.add measurable_fst)).sub
        ((hgm i k).comp_measurable measurable_snd)).enorm).pow_const p
    have hqN : ∀ i, (∫⁻ h, w h * q i h ^ p) ≤ ENNReal.ofReal (N i) ^ p := by
      intro i
      rw [ENNReal.ofReal_rpow_of_nonneg (hN0 i) hp0.le]
      refine le_trans (le_of_eq (lintegral_congr fun h => ?_)) (hGag i hθ)
      have hsh : ∀ᵐ x, G i k (x + h) = g i k (x + h) :=
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (hge i k le_rfl)
      have : q i h = eLpNorm (fun x => G i k (x + h) - G i k x) (ENNReal.ofReal p) volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hge i k le_rfl, hsh] with x hx hx'
        rw [hx, hx']
      rw [this]
    have hpt : ∀ h, eLpNorm (fun x => H k (x + h) - H k x) (ENNReal.ofReal p) volume ≤ ∑' i, q i h := by
      intro h
      by_cases htop : ∑' i, q i h = ⊤
      · rw [htop]
        exact le_top
      have hs := series_lp hp (fun i x => g i k (x + h) - g i k x) (fun i => hdm i h) htop
      refine le_of_eq_of_le (eLpNorm_congr_ae ?_) hs.2.2
      have hsh : ∀ᵐ x, Summable fun i => g i k (x + h) :=
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (hser k le_rfl).1
      filter_upwards [hsh, (hser k le_rfl).1] with x hx hx'
      exact (hx.tsum_sub hx').symm
    set f : ι → Point D → ℝ≥0∞ := fun i h => w h ^ (1 / p) * q i h with hf
    have hfp : ∀ (a b : ℝ≥0∞), (a ^ (1 / p) * b) ^ p = a * b ^ p := by
      intro a b
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
    have hmk := lintegral_tsum_rpow_le (μ := (volume : Measure (Point D))) hp f fun i =>
      ((hwm.pow_const _).mul (hqm i)).aemeasurable
    have hbound : (∑' i, (∫⁻ h, f i h ^ p) ^ (1 / p)) ≤ ENNReal.ofReal (∑' i, N i) := by
      rw [← hTs]
      refine ENNReal.tsum_le_tsum fun i => ?_
      have : (∫⁻ h, f i h ^ p) ≤ ENNReal.ofReal (N i) ^ p := by
        simp only [hf, hfp]
        exact hqN i
      have h' := ENNReal.rpow_le_rpow this (one_div_nonneg.2 hp0.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h'
    have hfin' := ENNReal.rpow_le_rpow (hmk.trans hbound) hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hT0 hp0.le] at hfin'
    refine le_trans (lintegral_mono fun h => ?_) hfin'
    change w h * _ ≤ (∑' i, w h ^ (1 / p) * q i h) ^ p
    rw [ENNReal.tsum_mul_left, hfp]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (hpt h) hp0.le) _

end SpacesSobolev

open SpacesSobolev in
theorem RegSobolevSum.proof : RegSobolevSum.Stmt := by
  intro D k θ p ι V _ _ _ _ N F S hp _ _ hF hN hS
  exact sum_sobolev N F S hp hF hN hS

end BoundaryLayers
