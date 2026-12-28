/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSharp.SobolevBounds
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! The integer and fractional Sobolev exclusions. -/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers.SpacesSharp

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem tendsto_local_eLpNorm {E : Type} [NormedAddCommGroup E]
    {g : Point D → E} {q : ℝ≥0∞} (hg : MemLp g q volume) (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hD : 1 ≤ D) (x h : Point D) (R : ℝ) :
    Tendsto (fun r : ℝ => eLpNorm g q (volume.restrict (ball (x + r • h) (r * R))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => (ENNReal.not_lt_zero ha).elim, fun ε hε => ?_⟩
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hη' : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨δ, hδ, hb⟩ := MemLp.eLpNorm_indicator_le hq hq' hg (ENNReal.half_pos hη.ne')
  have hv := tendsto_volume_scaled_ball (a := x) (h := h) (R := R) hD
  filter_upwards [hv.eventually_lt_const hδ] with r hr
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball]
  exact (hb _ measurableSet_ball hr.le).trans_lt ((ENNReal.half_lt_self hη.ne' hη').trans_le (min_le_left _ _))

private theorem tendsto_local_diff_eLpNorm {E : Type} [NormedAddCommGroup E]
    {g : Point D → E} {q : ℝ≥0∞} (hg : MemLp g q volume) (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hD : 1 ≤ D) (x h : Point D) (R : ℝ) :
    Tendsto (fun r : ℝ => eLpNorm (fun y => g (y + r • h) - g y) q (volume.restrict (ball x (r * R))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ha := tendsto_local_eLpNorm hg hq hq' hD x h R
  have hb := tendsto_local_eLpNorm hg hq hq' hD x 0 R
  simp only [smul_zero, add_zero] at hb
  have hsum := ha.add hb
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun r => ?_)
  have heq : (fun y : Point D => y + r • h) ⁻¹' ball (x + r • h) (r * R) = ball x (r * R) := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
  have hm := (measurePreserving_add_right (volume : Measure (Point D)) (r • h)).restrict_preimage
    (s := ball (x + r • h) (r * R)) measurableSet_ball
  rw [heq] at hm
  have hchange : eLpNorm (fun y => g (y + r • h)) q (volume.restrict (ball x (r * R))) =
      eLpNorm g q (volume.restrict (ball (x + r • h) (r * R))) :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable.restrict hm
  exact (eLpNorm_sub_le (μ := volume.restrict (ball x (r * R))) (f := fun y => g (y + r • h))
    (g := g) hq).trans_eq (by rw [hchange])

private theorem fractional_top {E : Type} [NormedAddCommGroup E]
    (hD : 1 ≤ D) (g : Point D → E) {p θ : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ)
    {h₀ : Point D} {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < ‖h₀‖)
    {K : ℝ≥0∞} (hK : 0 < K)
    (hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ h ∈ ball h₀ δ,
       K * ENNReal.ofReal (r ^ θ) ≤ eLpNorm (fun y => g (y + r • h) - g y) (ENNReal.ofReal p) volume) :
    ∫⁻ s : Point D, ENNReal.ofReal (‖s‖ ^ (-(D + θ * p))) *
      eLpNorm (fun y => g (y + s) - g y) (ENNReal.ofReal p) volume ^ p = ⊤ := by
  let W (s : Point D) := ENNReal.ofReal (‖s‖ ^ (-(D + θ * p))) *
    eLpNorm (fun y => g (y + s) - g y) (ENNReal.ofReal p) volume ^ p
  let H : ℝ := ‖h₀‖ + δ
  let C := ENNReal.ofReal (H ^ (-(D + θ * p))) * K ^ p
  have hC : 0 < C := by
    apply ENNReal.mul_pos
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by dsimp [H]; positivity) _)).ne'
    · exact (ENNReal.rpow_pos_of_nonneg hK (zero_le_one.trans hp)).ne'
  have hV : 0 < volume (ball (0 : Point D) δ) := measure_ball_pos _ _ hδ
  by_contra hfin
  change (∫⁻ s, W s) ≠ ⊤ at hfin
  have hlim := tendsto_setLIntegral_zero hfin (tendsto_volume_scaled_ball (a := (0 : Point D))
    (h := h₀) (R := δ) hD)
  simp only [zero_add] at hlim
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), C * volume (ball (0 : Point D) δ) ≤
      ∫⁻ s in ball (r • h₀) (r * δ), W s := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hbound] with r hr hh
    have hpoint (s : Point D) (hs : s ∈ ball (r • h₀) (r * δ)) :
        C * ENNReal.ofReal (r ^ (-(D : ℝ))) ≤ W s := by
      let h := r⁻¹ • s
      have he : r • h = s := by dsimp [h]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hd : ‖h - h₀‖ < δ := by
        rw [mem_ball, dist_eq_norm, ← he, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at hs
        exact lt_of_mul_lt_mul_left hs hr.le
      have hne : s ≠ 0 := by
        intro hz
        simp only [h, hz, smul_zero, zero_sub, norm_neg] at hd
        exact (hd.trans hδ₀).false
      have hH : ‖s‖ ≤ r * H := by
        rw [← he, norm_smul, Real.norm_of_nonneg hr.le]
        apply mul_le_mul_of_nonneg_left _ hr.le
        have := norm_add_le (h - h₀) h₀
        rw [sub_add_cancel] at this
        dsimp [H]
        linarith
      have hL := hh h (mem_ball_iff_norm.mpr hd)
      rw [he] at hL
      have hW : ENNReal.ofReal ((r * H) ^ (-(D + θ * p))) * (K * ENNReal.ofReal (r ^ θ)) ^ p ≤ W s := by
        have hm := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hne)
          hH (show -(D + θ * p) ≤ 0 from neg_nonpos.mpr (by positivity)))
        exact (mul_le_mul_left hm _).trans (mul_le_mul_right
          (ENNReal.rpow_le_rpow hL (zero_le_one.trans hp)) _)
      apply le_trans _ hW
      rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
        Real.mul_rpow hr.le (by dsimp [H]; positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      dsimp only [C]
      have hpow : ENNReal.ofReal (r ^ (-(D : ℝ))) =
          ENNReal.ofReal (r ^ (-(D + θ * p))) * ENNReal.ofReal (r ^ (θ * p)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
        congr 2
        ring
      rw [hpow]
      apply le_of_eq
      ac_rfl
    calc
      _ = ∫⁻ _ in ball (r • h₀) (r * δ), C * ENNReal.ofReal (r ^ (-(D : ℝ))) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.addHaar_ball_mul_of_pos _ _ hr,
          finrank_euclideanSpace_fin, ← Real.rpow_natCast]
        have hcan : ENNReal.ofReal (r ^ (-(D : ℝ))) * ENNReal.ofReal (r ^ (D : ℝ)) = 1 := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
            neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        rw [mul_assoc C, ← mul_assoc _ _ (volume _), hcan, one_mul]
      _ ≤ _ := setLIntegral_mono' measurableSet_ball hpoint
  exact (ENNReal.mul_pos hC.ne' hV.ne').not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev)

theorem sobolev_exclusion {F T : Point D → V} {x : Point D} {M : ℝ}
    (hD : 1 ≤ D) (hLip : ∀ y z, ‖F y - F z‖ ≤ M * ‖y - z‖)
    (hHom : ∀ s ≥ (0 : ℝ), ∀ z, T (s • z) = s • T z)
    (hNonlin : ∀ A : Point D →L[ℝ] V, T ≠ A)
    (hT : ∀ z, Tendsto (fun r => blowup F x r z) (𝓝[>] (0 : ℝ)) (𝓝 (T z)))
    {k : ℕ} {θ p N : ℝ} (hp : 1 ≤ p) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hk : (k : ℝ) + θ = 1 + D / p) :
    ¬ SobolevBound k θ p N F := by
  rintro ⟨G, hG, hseminorm⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hDp : 0 ≤ (D : ℝ) / p := by positivity
  have hk₀ : 1 ≤ k := by
    by_contra! he
    have : k = 0 := by omega
    simp [this] at hk
    linarith
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hg : MemLp (G k) (ENNReal.ofReal p) volume :=
    memLp_iff.mpr ((hG k le_rfl).2.trans_lt ENNReal.ofReal_lt_top)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hTL (y z : Point D) : ‖T y - T z‖ ≤ M * ‖y - z‖ :=
    le_of_tendsto ((hT y).sub (hT z)).norm (hpos.mono (fun _ hr => blowup_lipschitz hLip x hr y z))
  obtain ⟨φ, v, h, hφ, hc, hn⟩ := exists_weak_diff_test hTL hHom hNonlin hk₀
  obtain ⟨ε, hε, δ, hδ, hlow⟩ := weak_test_uniform hLip hT hφ hc v h hn
  obtain ⟨R, _, C, hC, hupper⟩ := weak_blowup_pair_bound (hG k le_rfl).1 hφ hc v x hp hk
  by_cases hz : θ = 0
  · subst θ
    have hnorm := tendsto_local_diff_eLpNorm hg hp' ENNReal.ofReal_ne_top hD x h R
    have hz := ENNReal.Tendsto.const_mul hnorm (Or.inr hC)
    simp only [mul_zero] at hz
    apply hε.not_ge
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
    filter_upwards [hpos, hlow] with r hr hb
    exact (hb h (mem_ball_self hδ)).trans (by simpa using hupper h r hr)
  · have hhp : 0 < ‖h‖ := by
      rw [norm_pos_iff]
      rintro rfl
      simp at hn
    let δ' := min δ (‖h‖ / 2)
    have hδ' : 0 < δ' := lt_min hδ (half_pos hhp)
    have hδ'' : δ' < ‖h‖ := (min_le_right _ _).trans_lt (by linarith)
    let K := ε / (C + 1)
    have hC' : C + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC, ENNReal.one_ne_top⟩
    have hK : 0 < K := ENNReal.div_pos hε.ne' hC'
    have hL : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ ball h δ',
        K * ENNReal.ofReal (r ^ θ) ≤ eLpNorm (fun y => G k (y + r • u) - G k y) (ENNReal.ofReal p) volume := by
      filter_upwards [hpos, hlow] with r hr hb
      intro u hu
      have hB := (hb u (ball_subset_ball (min_le_left _ _) hu)).trans (hupper u r hr)
      have ha : ε ≤ (C + 1) * ENNReal.ofReal (r ^ (-θ)) *
          eLpNorm (fun y => G k (y + r • u) - G k y) (ENNReal.ofReal p) volume :=
        hB.trans (by
          gcongr
          · exact le_self_add
          · exact Measure.restrict_le_self)
      have hpow : ENNReal.ofReal (r ^ θ) * ENNReal.ofReal (r ^ (-θ)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      have hc₀ : C + 1 ≠ 0 := by positivity
      have hK' : K * (C + 1) = ε := ENNReal.div_mul_cancel hc₀ hC'
      let B := (C + 1) * ENNReal.ofReal (r ^ (-θ))
      have hB₀ : B ≠ 0 := mul_ne_zero hc₀ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
      have hB₁ : B ≠ ⊤ := ENNReal.mul_ne_top hC' ENNReal.ofReal_ne_top
      apply (ENNReal.mul_le_mul_iff_left hB₀ hB₁).mp
      calc
        _ = (K * (C + 1)) * (ENNReal.ofReal (r ^ θ) * ENNReal.ofReal (r ^ (-θ))) := by dsimp [B]; ac_rfl
        _ = ε := by rw [hK', hpow, mul_one]
        _ ≤ _ := ha.trans_eq (mul_comm _ _)
    have ht := fractional_top hD (G k) hp (hθ₀.lt_of_ne (Ne.symm hz)) hδ' hδ'' hK hL
    have hfin := hseminorm (hθ₀.lt_of_ne (Ne.symm hz))
    rw [ht] at hfin
    exact ENNReal.ofReal_ne_top (top_unique hfin)

end BoundaryLayers.SpacesSharp
