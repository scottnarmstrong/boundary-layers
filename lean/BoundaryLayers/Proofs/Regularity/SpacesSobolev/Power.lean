/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSobolev.Tools
public import BoundaryLayers.Proofs.Regularity.ConeSpaces.Weak
import all BoundaryLayers.Proofs.Regularity.ConeSpaces.Weak
import Mathlib.Analysis.Calculus.MeanValue

/-! A function with one singular point and derivatives bounded by powers of the distance belongs to `W^{k + θ, p}`. -/

public section

open MeasureTheory Set Filter Module
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

namespace SpacesSobolev

private theorem rpow_comparable {r ρ e : ℝ} (hr : 0 < r) (h1 : r / 2 ≤ ρ) (h2 : ρ ≤ 2 * r) :
    ρ ^ e ≤ 2 ^ |e| * r ^ e := by
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he, ← Real.mul_rpow zero_le_two hr.le]
    exact Real.rpow_le_rpow (by linarith) h2 he
  · rw [abs_of_neg he, Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
      ← Real.mul_rpow (by norm_num) hr.le, inv_mul_eq_div]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 he.le

/-- The bound for the difference of the derivative of order `k`. -/
private theorem diff_pointwise {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {i k : ℕ} {δ N : ℝ}
    {a : Point D} {F : Point D → V} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 ≤ N) (hsm : ContDiffOn ℝ ∞ F {a}ᶜ)
    (hfar : ∀ m x, 1 < ‖x - a‖ → iteratedFDeriv ℝ m F x = 0)
    (h0 : ∀ x, x ≠ a → ‖iteratedFDeriv ℝ k F x‖ ≤ N * ‖x - a‖ ^ ((i : ℝ) - k))
    (h1 : ∀ x, x ≠ a → ‖iteratedFDeriv ℝ (k + 1) F x‖ ≤ N * ‖x - a‖ ^ ((i : ℝ) - k - 1))
    (x h : Point D) (hh : ‖h‖ ≤ 1) (hh0 : h ≠ 0) (hx : x ≠ a) (hxh : x + h ≠ a) :
    ‖iteratedFDeriv ℝ k F (x + h) - iteratedFDeriv ℝ k F x‖ ≤
      (3 ^ δ + 2 ^ |(i : ℝ) - k - 1|) * N * ‖h‖ ^ δ *
        (radial D 4 ((i : ℝ) - k - δ) (x - a) + radial D 4 ((i : ℝ) - k - δ) (x + h - a)) := by
  set t := ‖h‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 hh0
  set e : ℝ := (i : ℝ) - k - δ with he
  set r := ‖x - a‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have htr : ‖x + h - a‖ ≤ r + t := by
    rw [add_sub_right_comm]
    exact norm_add_le _ _
  have htl : r - t ≤ ‖x + h - a‖ := by
    have h2 := norm_sub_norm_le (x - a) (-h)
    rwa [norm_neg, sub_neg_eq_add, sub_add_eq_add_sub] at h2
  set K : ℝ := 3 ^ δ + 2 ^ |(i : ℝ) - k - 1| with hK
  have hw : 0 ≤ radial D 4 e (x - a) := radial_nonneg _ _ _ _
  have hw' : 0 ≤ radial D 4 e (x + h - a) := radial_nonneg _ _ _ _
  have htδ : 0 ≤ t ^ δ := Real.rpow_nonneg ht0.le _
  rcases le_or_gt r (2 * t) with hnear | hfar2
  · have hterm : ∀ y, y ≠ a → ‖y - a‖ ≤ 3 * t →
        ‖iteratedFDeriv ℝ k F y‖ ≤ 3 ^ δ * N * t ^ δ * radial D 4 e (y - a) := by
      intro y hy hyt
      have hρ : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      rw [radial_of_lt _ (by linarith)]
      refine (h0 y hy).trans ?_
      have hsplit : ‖y - a‖ ^ ((i : ℝ) - k) = ‖y - a‖ ^ δ * ‖y - a‖ ^ e := by
        rw [← Real.rpow_add hρ, he]
        ring_nf
      have hle : ‖y - a‖ ^ δ ≤ 3 ^ δ * t ^ δ := by
        rw [← Real.mul_rpow (by norm_num) ht0.le]
        exact Real.rpow_le_rpow hρ.le hyt hδ.le
      rw [hsplit]
      calc N * (‖y - a‖ ^ δ * ‖y - a‖ ^ e) ≤ N * ((3 ^ δ * t ^ δ) * ‖y - a‖ ^ e) := by gcongr
        _ = 3 ^ δ * N * t ^ δ * ‖y - a‖ ^ e := by ring
    have hK3 : (3 : ℝ) ^ δ ≤ K := le_add_of_nonneg_right (by positivity)
    calc ‖iteratedFDeriv ℝ k F (x + h) - iteratedFDeriv ℝ k F x‖
        ≤ ‖iteratedFDeriv ℝ k F (x + h)‖ + ‖iteratedFDeriv ℝ k F x‖ := norm_sub_le _ _
      _ ≤ 3 ^ δ * N * t ^ δ * radial D 4 e (x + h - a) + 3 ^ δ * N * t ^ δ * radial D 4 e (x - a) :=
          add_le_add (hterm _ hxh (by linarith)) (hterm _ hx (by linarith))
      _ = 3 ^ δ * N * t ^ δ * (radial D 4 e (x - a) + radial D 4 e (x + h - a)) := by ring
      _ ≤ K * N * t ^ δ * (radial D 4 e (x - a) + radial D 4 e (x + h - a)) := by gcongr
  · rcases le_or_gt r 2 with hr2 | hr2
    swap
    · rw [hfar k x (by rw [← hr]; linarith), hfar k (x + h) (by linarith), sub_zero, norm_zero]
      positivity
    have hseg : ∀ z ∈ segment ℝ x (x + h), r / 2 ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ 2 * r := by
      intro z hz
      have hzx : ‖z - x‖ ≤ t := by
        have h2 := norm_sub_le_of_mem_segment hz
        rwa [add_sub_cancel_left] at h2
      have h3 : ‖z - a‖ ≤ r + t := by
        have h4 := norm_add_le (z - x) (x - a)
        rw [sub_add_sub_cancel] at h4
        linarith
      have h5 : r ≤ t + ‖z - a‖ := by
        have h4 := norm_add_le (x - z) (z - a)
        rw [sub_add_sub_cancel, norm_sub_rev x z] at h4
        linarith
      constructor <;> linarith
    have hne : ∀ z ∈ segment ℝ x (x + h), z ≠ a := fun z hz =>
      sub_ne_zero.1 (norm_pos_iff.1 (lt_of_lt_of_le (half_pos hr0) (hseg z hz).1))
    have hdiff : ∀ z ∈ segment ℝ x (x + h), DifferentiableAt ℝ (iteratedFDeriv ℝ k F) z := fun z hz =>
      (hsm.contDiffAt (isOpen_compl_singleton.mem_nhds (hne z hz))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    have hbound : ∀ z ∈ segment ℝ x (x + h), ‖fderiv ℝ (iteratedFDeriv ℝ k F) z‖ ≤
        N * (2 ^ |(i : ℝ) - k - 1| * r ^ ((i : ℝ) - k - 1)) := by
      intro z hz
      rw [norm_fderiv_iteratedFDeriv]
      exact (h1 z (hne z hz)).trans
        (mul_le_mul_of_nonneg_left (rpow_comparable hr0 (hseg z hz).1 (hseg z hz).2) hN)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_segment x (x + h))
      (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
    rw [add_sub_cancel_left, ← ht] at hmv
    have hpow : r ^ ((i : ℝ) - k - 1) * t ≤ t ^ δ * r ^ e := by
      have hsplit : r ^ ((i : ℝ) - k - 1) = r ^ (δ - 1) * r ^ e := by
        rw [← Real.rpow_add hr0, he]
        ring_nf
      have hle : r ^ (δ - 1) ≤ t ^ (δ - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      have htt : t ^ (δ - 1) * t = t ^ δ := by
        rw [Real.rpow_sub_one ht0.ne', div_mul_cancel₀ _ ht0.ne']
      rw [hsplit]
      calc r ^ (δ - 1) * r ^ e * t ≤ t ^ (δ - 1) * r ^ e * t := by gcongr
        _ = t ^ δ * r ^ e := by rw [mul_right_comm, htt]
    have hK2 : (2 : ℝ) ^ |(i : ℝ) - k - 1| ≤ K := le_add_of_nonneg_left (by positivity)
    rw [radial_of_lt e (show ‖x - a‖ < 4 by rw [← hr]; linarith), ← hr]
    have hre : 0 ≤ r ^ e := Real.rpow_nonneg hr0.le _
    calc ‖iteratedFDeriv ℝ k F (x + h) - iteratedFDeriv ℝ k F x‖
        ≤ N * (2 ^ |(i : ℝ) - k - 1| * r ^ ((i : ℝ) - k - 1)) * t := hmv
      _ = 2 ^ |(i : ℝ) - k - 1| * N * (r ^ ((i : ℝ) - k - 1) * t) := by ring
      _ ≤ K * N * (t ^ δ * r ^ e) := by gcongr
      _ = K * N * t ^ δ * r ^ e := by ring
      _ ≤ K * N * t ^ δ * (r ^ e + radial D 4 e (x + h - a)) := by
          gcongr
          exact le_add_of_nonneg_right hw'

open ConeSpaces in
/-- The classical derivatives are the weak ones. -/
private theorem weak_power {D i k : ℕ} {p N : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {a : Point D} {F : Point D → V} (hD : 1 ≤ D) (hp : 1 ≤ p)
    (hkp : ∀ j ≤ k, 0 < D + ((i : ℝ) - j) * p) (hsm : ContDiffOn ℝ ∞ F {a}ᶜ)
    (hmeas : ∀ m : ℕ, AEStronglyMeasurable (iteratedFDeriv ℝ m F) volume)
    (hb' : ∀ j ≤ k, ∀ x, x ≠ a → ‖iteratedFDeriv ℝ j F x‖ ≤ N * radial D 4 ((i : ℝ) - j) (x - a))
    (hloc : ∀ j ≤ k, LocallyIntegrable (revDeriv F j) volume) (hFloc : LocallyIntegrable F volume) :
    ∀ j ≤ k, WeakDeriv j F (revDeriv F j) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  -- integrability of the powers
  have hint : ∀ (e : ℝ), 0 < D + e → Integrable (fun x => radial D 4 e (x - a)) volume := by
    intro e he
    have h := radial_memLp hD 4 (e := e) (p := 1) one_pos (by linarith)
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at h
    exact h.comp_sub_right a
  refine weak_of_parts F k hloc hFloc fun j hj w u φ hφ hφc => ?_
  set g : Point D → V := fun x => iteratedFDeriv ℝ j F x w with hg
  have hjk : j ≤ k := by omega
  have hcD : 0 < D + ((i : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
    have h1 := hkp (j + 1) hj
    by_contra h2
    push Not at h2
    have h3 : (i : ℝ) - ((j + 1 : ℕ) : ℝ) ≤ 0 := by linarith
    have h4 : ((i : ℝ) - ((j + 1 : ℕ) : ℝ)) * p ≤ ((i : ℝ) - ((j + 1 : ℕ) : ℝ)) * 1 :=
      mul_le_mul_of_nonpos_left hp h3
    linarith
  have hcj : 0 < D + ((i : ℝ) - j) := by
    push_cast at hcD
    linarith
  set P : ℝ := ∏ l, ‖w l‖ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hgm : AEStronglyMeasurable g volume :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point D) V w).continuous.comp_aestronglyMeasurable
      (hmeas j)
  have hgb : ∀ x, x ≠ a → ‖g x‖ ≤ N * radial D 4 ((i : ℝ) - j) (x - a) * P := fun x hx =>
    ((iteratedFDeriv ℝ j F x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hb' j hjk x hx) hP0)
  have hgd : ∀ x, x ≠ a → DifferentiableAt ℝ g x := fun x hx =>
    ((hsm.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top j)).continuousMultilinear_apply_const w
  have hgi : Integrable g volume := by
    refine (((hint _ hcj).const_mul N).mul_const P).mono' hgm ?_
    filter_upwards [Measure.ae_ne volume a] with x hx using hgb x hx
  have hdg_eq : ∀ᵐ x : Point D, fderiv ℝ g x u = iteratedFDeriv ℝ (j + 1) F x (Fin.cons u w) := by
    filter_upwards [Measure.ae_ne volume a] with x hx
    exact fderiv_iterated_apply (hsm.contDiffAt (isOpen_compl_singleton.mem_nhds hx)) j w u
  have hdgi : Integrable (fun x => fderiv ℝ g x u) volume := by
    refine Integrable.congr ?_ (hdg_eq.mono fun x hx => hx.symm)
    refine (((hint _ hcD).const_mul N).mul_const (∏ l, ‖(Fin.cons u w : Fin (j + 1) → Point D) l‖)).mono'
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => Point D) V
        (Fin.cons u w)).continuous.comp_aestronglyMeasurable (hmeas (j + 1))) ?_
    filter_upwards [Measure.ae_ne volume a] with x hx
    exact ((iteratedFDeriv ℝ (j + 1) F x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb' (j + 1) hj x hx) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hsing : Integrable (fun x => ‖x - a‖⁻¹ * ‖g x‖) volume := by
    refine (((hint _ hcD).const_mul N).mul_const P).mono'
      ((measurable_id.sub_const a).norm.inv.aestronglyMeasurable.mul hgm.norm) ?_
    filter_upwards [Measure.ae_ne volume a] with x hx
    have h0 : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (hgb x hx) (inv_nonneg.2 (norm_nonneg _))).trans ?_
    have hrad : ‖x - a‖⁻¹ * radial D 4 ((i : ℝ) - j) (x - a) =
        radial D 4 ((i : ℝ) - ((j + 1 : ℕ) : ℝ)) (x - a) := by
      rcases lt_or_ge ‖x - a‖ 4 with h4 | h4
      · rw [radial_of_lt _ h4, radial_of_lt _ h4, Nat.cast_succ, ← sub_sub, Real.rpow_sub_one h0.ne',
          inv_mul_eq_div]
      · have h5 : x - a ∉ Metric.ball (0 : Point D) 4 := by simpa using h4
        rw [radial, radial, indicator_of_notMem h5, indicator_of_notMem h5, mul_zero]
    rw [← hrad]
    exact le_of_eq (by ring)
  rw [integral_parts_puncture hD a u g hgd hgi hdgi hsing φ hφ hφc]
  exact congrArg Neg.neg (integral_congr_ae (hdg_eq.mono fun x hx => by dsimp only; rw [hx]))

/-- The `L^p` norm of the differences of the derivative of order `k`. -/
private theorem diff_norm {D i k : ℕ} {p δ N Ek : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Point D} {F : Point D → V} (hD : 1 ≤ D) (hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : 0 ≤ N)
    (hsm : ContDiffOn ℝ ∞ F {a}ᶜ) (hfar : ∀ m x, 1 < ‖x - a‖ → iteratedFDeriv ℝ m F x = 0)
    (h0 : ∀ x, x ≠ a → ‖iteratedFDeriv ℝ k F x‖ ≤ N * ‖x - a‖ ^ ((i : ℝ) - k))
    (h1 : ∀ x, x ≠ a → ‖iteratedFDeriv ℝ (k + 1) F x‖ ≤ N * ‖x - a‖ ^ ((i : ℝ) - k - 1))
    (hw : MemLp (radial D 4 ((i : ℝ) - k - δ)) (ENNReal.ofReal p) volume) (hEk : 0 ≤ Ek)
    (hrm : AEStronglyMeasurable (revDeriv F k) volume)
    (hnorm : eLpNorm (revDeriv F k) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (N * Ek)) (h : Point D) :
    eLpNorm (fun x => revDeriv F k (x + h) - revDeriv F k x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (N * (2 * (3 ^ δ + 2 ^ |(i : ℝ) - k - 1|) *
        (eLpNorm (radial D 4 ((i : ℝ) - k - δ)) (ENNReal.ofReal p) volume).toReal + 2 * Ek) *
          min (‖h‖ ^ δ) 1) := by
  set K : ℝ := 3 ^ δ + 2 ^ |(i : ℝ) - k - 1| with hK
  have hK0 : 0 ≤ K := by positivity
  set W : ℝ := (eLpNorm (radial D 4 ((i : ℝ) - k - δ)) (ENNReal.ofReal p) volume).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have htr : ∀ v : Point D, eLpNorm (fun x => radial D 4 ((i : ℝ) - k - δ) (x + v)) (ENNReal.ofReal p) volume =
      eLpNorm (radial D 4 ((i : ℝ) - k - δ)) (ENNReal.ofReal p) volume := fun v =>
    eLpNorm_comp_measurePreserving hw.aestronglyMeasurable (measurePreserving_add_right volume v)
  rcases eq_or_ne h 0 with rfl | hh0
  · have h2 : eLpNorm (fun x => revDeriv F k (x + 0) - revDeriv F k x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal 0 * eLpNorm (revDeriv F k) (ENNReal.ofReal p) volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => ?_) _
      · simp only [add_zero, sub_self]
        exact aestronglyMeasurable_const
      · rw [add_zero, sub_self, norm_zero, zero_mul]
    rw [ENNReal.ofReal_zero, zero_mul] at h2
    exact h2.trans zero_le
  have hsh : AEStronglyMeasurable (fun x => revDeriv F k (x + h)) volume :=
    hrm.comp_measurePreserving (measurePreserving_add_right volume h)
  rcases le_or_gt ‖h‖ 1 with hh | hh
  · rw [min_eq_left (Real.rpow_le_one (norm_nonneg _) hh hδ0.le)]
    set w := radial D 4 ((i : ℝ) - k - δ) with hwdef
    set c : ℝ := K * N * ‖h‖ ^ δ with hc
    have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hK0 hN) (Real.rpow_nonneg (norm_nonneg _) _)
    have hw1 : AEStronglyMeasurable (fun x => w (x + -a)) volume :=
      hw.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume (-a))
    have hw2 : AEStronglyMeasurable (fun x => w (x + (h - a))) volume :=
      hw.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume (h - a))
    have h2 : eLpNorm (fun x => revDeriv F k (x + h) - revDeriv F k x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal c * eLpNorm (fun x => w (x + -a) + w (x + (h - a))) (ENNReal.ofReal p) volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hsh.sub hrm) ?_ _
      have hne : ∀ᵐ x : Point D, x + h ≠ a :=
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (Measure.ae_ne volume a)
      filter_upwards [Measure.ae_ne volume a, hne] with x hx hxh
      rw [Pi.sub_apply, norm_revDeriv_sub, Real.norm_of_nonneg
        (add_nonneg (radial_nonneg _ _ _ _) (radial_nonneg _ _ _ _)), ← sub_eq_add_neg,
        ← add_sub_assoc]
      exact diff_pointwise hδ0 hδ1 hN hsm hfar h0 h1 x h hh hh0 hx hxh
    have h3 := h2.trans (mul_le_mul_right (eLpNorm_add_le hp1) _)
    rw [htr, htr, ← ENNReal.ofReal_toReal hw.eLpNorm_ne_top, ← hW,
      ← ENNReal.ofReal_add hW0 hW0, ← ENNReal.ofReal_mul hc0] at h3
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : 0 ≤ N * (2 * Ek) * ‖h‖ ^ δ :=
      mul_nonneg (mul_nonneg hN (mul_nonneg zero_le_two (hEk))) (Real.rpow_nonneg (norm_nonneg _) _)
    calc c * (W + W) ≤ c * (W + W) + N * (2 * Ek) * ‖h‖ ^ δ := le_add_of_nonneg_right h4
      _ = N * (2 * K * W + 2 * Ek) * ‖h‖ ^ δ := by rw [hc]; ring
  · rw [min_eq_right (Real.one_le_rpow hh.le hδ0.le), mul_one]
    have h2 := eLpNorm_sub_le (f := fun x => revDeriv F k (x + h)) (g := revDeriv F k) (μ := volume) hp1
    have h3 : eLpNorm (fun x => revDeriv F k (x + h)) (ENNReal.ofReal p) volume =
        eLpNorm (revDeriv F k) (ENNReal.ofReal p) volume :=
      eLpNorm_comp_measurePreserving hrm (measurePreserving_add_right volume h)
    rw [h3] at h2
    refine h2.trans ((add_le_add hnorm hnorm).trans ?_)
    have h4 : 0 ≤ N * Ek := mul_nonneg hN (hEk)
    rw [← ENNReal.ofReal_add h4 h4]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : 0 ≤ N * (2 * K * W) := mul_nonneg hN (mul_nonneg (mul_nonneg zero_le_two hK0) hW0)
    calc N * Ek + N * Ek ≤ N * Ek + N * Ek + N * (2 * K * W) := le_add_of_nonneg_right h5
      _ = N * (2 * K * W + 2 * Ek) := by ring

end SpacesSobolev

open SpacesSobolev in
theorem RegPowerSobolev.proof : RegPowerSobolev.Stmt := by
  intro D i k θ p hD hi hp hθ hθ1 hcrit
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hcrit' : 0 < D + ((i : ℝ) - k - θ) * p := by
    have h1 : (k + θ - i) * p < D := by
      rw [← lt_div_iff₀ hp0]
      linarith
    linarith
  -- the exponent of the increment
  set m : ℝ := min p (D + ((i : ℝ) - k) * p) with hm
  have hθm : θ * p < m := by
    refine lt_min ?_ (by linarith)
    calc θ * p < 1 * p := mul_lt_mul_of_pos_right hθ1 hp0
      _ = p := one_mul p
  set δ : ℝ := (θ * p + m) / 2 / p with hδ
  have hδp : δ * p = (θ * p + m) / 2 := by rw [hδ, div_mul_cancel₀ _ hp0.ne']
  have hθp : 0 ≤ θ * p := mul_nonneg hθ hp0.le
  have hδ0 : 0 < δ := div_pos (by linarith) hp0
  have hθδ : θ < δ := by
    rw [hδ, lt_div_iff₀ hp0]
    linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one hp0]
    have := min_le_left p (D + ((i : ℝ) - k) * p)
    linarith
  have hw : MemLp (radial D 4 ((i : ℝ) - k - δ)) (ENNReal.ofReal p) volume := by
    refine radial_memLp hD 4 hp0 ?_
    have h1 := min_le_right p (D + ((i : ℝ) - k) * p)
    have h2 : ((i : ℝ) - k - δ) * p = ((i : ℝ) - k) * p - δ * p := by ring
    linarith
  have hkp : ∀ j ≤ k, 0 < D + ((i : ℝ) - j) * p := by
    intro j hj
    have h1 : (j : ℝ) ≤ k := by exact_mod_cast hj
    have h2 : ((i : ℝ) - k - θ) * p ≤ ((i : ℝ) - j) * p := mul_le_mul_of_nonneg_right (by linarith) hp0.le
    linarith
  have hE : ∀ j ≤ k, MemLp (radial D 4 ((i : ℝ) - j)) (ENNReal.ofReal p) volume := fun j hj =>
    radial_memLp hD 4 hp0 (hkp j hj)
  set E : ℕ → ℝ := fun j => (eLpNorm (radial D 4 ((i : ℝ) - j)) (ENNReal.ofReal p) volume).toReal with hEdef
  have hE0 : ∀ j, 0 ≤ E j := fun j => ENNReal.toReal_nonneg
  set W : ℝ := (eLpNorm (radial D 4 ((i : ℝ) - k - δ)) (ENNReal.ofReal p) volume).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  set K : ℝ := 3 ^ δ + 2 ^ |(i : ℝ) - k - 1| with hK
  have hK0 : 0 ≤ K := by positivity
  set M₀ : ℝ := 2 * K * W + 2 * E k with hM₀
  have hM₀0 : 0 ≤ M₀ := by have := hE0 k; positivity
  have hgag : ∃ A ≥ 0, 0 < θ → ∀ (V : Type) [NormedAddCommGroup V] (G : Point D → V) (M : ℝ), 0 ≤ M →
      (∀ h, eLpNorm (fun x => G (x + h) - G x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (M * min (‖h‖ ^ δ) 1)) →
      ∫⁻ h : Point D, ENNReal.ofReal (‖h‖ ^ (-(D + θ * p))) *
        eLpNorm (fun x => G (x + h) - G x) (ENNReal.ofReal p) volume ^ p ≤ ENNReal.ofReal ((A * M) ^ p) := by
    by_cases h : 0 < θ
    · obtain ⟨A, hA, H⟩ := gagliardo hD h hθδ hp
      exact ⟨A, hA.le, fun _ => H⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  obtain ⟨A, hA0, hA⟩ := hgag
  have hsumE : 0 ≤ ∑ j ∈ Finset.range (k + 1), E j := Finset.sum_nonneg fun j _ => hE0 j
  have hAM : 0 ≤ A * M₀ := mul_nonneg hA0 hM₀0
  refine ⟨(∑ j ∈ Finset.range (k + 1), E j) + A * M₀ + 1, by linarith, ?_⟩
  intro V _ _ _ N a F hFa hFsupp hsm hbound
  set C : ℝ := (∑ j ∈ Finset.range (k + 1), E j) + A * M₀ + 1 with hC
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hkn : k ≤ ⌈(k : ℝ) + θ⌉₊ := by
    have h1 : (k : ℝ) ≤ ⌈(k : ℝ) + θ⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast h1
  have hN : 0 ≤ N := by
    set y : Point D := a + EuclideanSpace.single ⟨0, hD⟩ 1 with hy
    have hy1 : ‖y - a‖ = 1 := by simp [hy]
    have hya : y ≠ a := sub_ne_zero.1 (norm_pos_iff.1 (by rw [hy1]; exact one_pos))
    have h := (norm_nonneg _).trans (hbound 0 (Nat.zero_le _) y hya)
    rwa [hy1, one_zpow, mul_one] at h
  have hfar : ∀ m x, 1 < ‖x - a‖ → iteratedFDeriv ℝ m F x = 0 := by
    intro m x hx
    have hopen : IsOpen {y : Point D | 1 < ‖y - a‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have : F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hFsupp y (le_of_lt hy)
    rw [(this.iteratedFDeriv ℝ m).eq_of_nhds]
    simp
  have hb : ∀ j ≤ ⌈(k : ℝ) + θ⌉₊, ∀ x, x ≠ a →
      ‖iteratedFDeriv ℝ j F x‖ ≤ N * ‖x - a‖ ^ ((i : ℝ) - j) := by
    intro j hj x hx
    refine (hbound j hj x hx).trans_eq ?_
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  have hb' : ∀ j ≤ k, ∀ x, x ≠ a → ‖iteratedFDeriv ℝ j F x‖ ≤ N * radial D 4 ((i : ℝ) - j) (x - a) := by
    intro j hj x hx
    rcases lt_or_ge ‖x - a‖ 4 with h4 | h4
    · rw [radial_of_lt _ h4]
      exact hb j (hj.trans hkn) x hx
    · rw [hfar j x (by linarith), norm_zero]
      exact mul_nonneg hN (radial_nonneg _ _ _ _)
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (iteratedFDeriv ℝ m F) volume := by
    intro m
    have hc : ContinuousOn (iteratedFDeriv ℝ m F) {a}ᶜ := by
      refine (hsm.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        isOpen_compl_singleton.uniqueDiffOn).congr fun x hx => ?_
      exact (iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton hx).symm
    have := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton a).compl
    rwa [restrict_compl_singleton] at this
  have hrm : ∀ m : ℕ, AEStronglyMeasurable (revDeriv F m) volume := fun m =>
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Point D) V Fin.revPerm).continuous.comp_aestronglyMeasurable
      (hmeas m)
  have htr : ∀ (e : ℝ) (v : Point D), MemLp (radial D 4 e) (ENNReal.ofReal p) volume →
      eLpNorm (fun x => radial D 4 e (x + v)) (ENNReal.ofReal p) volume =
        eLpNorm (radial D 4 e) (ENNReal.ofReal p) volume := fun e v h =>
    eLpNorm_comp_measurePreserving h.aestronglyMeasurable (measurePreserving_add_right volume v)
  have hnorm : ∀ j ≤ k, eLpNorm (revDeriv F j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (N * E j) := by
    intro j hj
    have h1 : eLpNorm (revDeriv F j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal N * eLpNorm (fun x => radial D 4 ((i : ℝ) - j) (x + -a)) (ENNReal.ofReal p) volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hrm j) ?_ _
      filter_upwards [Measure.ae_ne volume a] with x hx
      rw [norm_revDeriv, Real.norm_of_nonneg (radial_nonneg _ _ _ _), ← sub_eq_add_neg]
      exact hb' j hj x hx
    rw [htr _ _ (hE j hj)] at h1
    rw [ENNReal.ofReal_mul hN, hEdef]
    dsimp only
    rwa [ENNReal.ofReal_toReal (hE j hj).eLpNorm_ne_top]
  have hloc : ∀ j ≤ k, LocallyIntegrable (revDeriv F j) volume := fun j hj =>
    MemLp.locallyIntegrable ((hnorm j hj).trans_lt ENNReal.ofReal_lt_top) hp1
  have hFm : AEStronglyMeasurable F volume := by
    refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Point D) V 0).continuous.comp_aestronglyMeasurable
      (hmeas 0)).congr (Eventually.of_forall fun x => ?_)
    simp
  have hFloc : LocallyIntegrable F volume := by
    refine (hloc 0 (Nat.zero_le _)).mono hFm (Eventually.of_forall fun x => ?_)
    rw [norm_revDeriv, norm_iteratedFDeriv_zero]
  have hweak : ∀ j ≤ k, WeakDeriv j F (revDeriv F j) :=
    weak_power hD hp hkp hsm hmeas hb' hloc hFloc
  refine ⟨revDeriv F, fun j hj => ⟨hweak j hj, (hnorm j hj).trans (ENNReal.ofReal_le_ofReal ?_)⟩, fun hθ0 => ?_⟩
  · rw [mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ hN
    have h1 : E j ≤ ∑ j ∈ Finset.range (k + 1), E j :=
      Finset.single_le_sum (fun j _ => hE0 j) (Finset.mem_range.2 (by omega))
    linarith
  have hceil : ⌈(k : ℝ) + θ⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    constructor
    · simpa using hθ0
    · push_cast
      linarith
  have h1 : ∀ x, x ≠ a → ‖iteratedFDeriv ℝ (k + 1) F x‖ ≤ N * ‖x - a‖ ^ ((i : ℝ) - k - 1) := by
    intro x hx
    have h := hb (k + 1) hceil.ge x hx
    rwa [Nat.cast_succ, ← sub_sub] at h
  have hdiff : ∀ h, eLpNorm (fun x => revDeriv F k (x + h) - revDeriv F k x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (N * M₀ * min (‖h‖ ^ δ) 1) := by
    rw [hM₀, hK, hW]
    exact diff_norm hD hp1 hδ0 hδ1 hN hsm hfar (hb k hkn) h1 hw (hE0 k) (hrm k) (hnorm k le_rfl)
  have hmain := hA hθ0 _ (revDeriv F k) (N * M₀) (mul_nonneg hN hM₀0) hdiff
  refine hmain.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (mul_nonneg hA0 (mul_nonneg hN hM₀0)) ?_ hp0.le))
  calc A * (N * M₀) = (A * M₀) * N := by ring
    _ ≤ C * N := mul_le_mul_of_nonneg_right (by linarith) hN

end BoundaryLayers
