/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSharp.Differences
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Critical Besov lower bounds. -/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace BoundaryLayers.SpacesSharp

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem ball_lower {f : Point D → V} {p : ℝ≥0∞} (hp : p ≠ 0)
    {a : Point D} {δ ε r : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 < r)
    (hb : ∀ y ∈ ball a (r * δ), r * ε ≤ ‖f y‖) :
    ENNReal.ofReal ε * volume (ball (0 : Point D) δ) ^ (1 / p.toReal) *
        ENNReal.ofReal (r ^ (1 + D / p.toReal)) ≤ eLpNorm f p volume := by
  let s := ball a (r * δ)
  have hs : volume.restrict s ≠ 0 := by
    intro hz
    have h := congrArg (fun μ : Measure (Point D) => μ univ) hz
    simp [s, measure_ball_pos _ _ (mul_pos hr hδ) |>.ne'] at h
  calc
    _ = eLpNorm (fun _ : Point D => r * ε) p (volume.restrict s) := by
      rw [eLpNorm_const _ hp hs, Measure.restrict_apply_univ]
      dsimp only [s]
      rw [Measure.addHaar_ball_mul_of_pos _ _ hr, finrank_euclideanSpace_fin,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← Real.rpow_natCast,
        ← ENNReal.ofReal_rpow_of_pos (p := (D : ℝ)) hr,
        ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hr]
      simp only [Real.enorm_eq_ofReal_abs, abs_of_pos (mul_pos hr hε)]
      rw [Real.rpow_add hr, Real.rpow_one, ENNReal.ofReal_mul hr.le,
        ENNReal.ofReal_mul hr.le, mul_one_div]
      ac_rfl
    _ ≤ eLpNorm f p (volume.restrict s) := by
      apply eLpNorm_mono_ae aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simpa only [Real.norm_of_nonneg (mul_nonneg hr.le hε.le)] using hb y hy
    _ ≤ _ := eLpNorm_mono_measure f Measure.restrict_le_self

theorem diff_lower_bound {F T : Point D → V} {x : Point D} {M : ℝ}
    (hLip : ∀ y z, ‖F y - F z‖ ≤ M * ‖y - z‖)
    (hHom : ∀ s ≥ (0 : ℝ), ∀ z, T (s • z) = s • T z)
    (hNonlin : ∀ A : Point D →L[ℝ] V, T ≠ A)
    (hT : ∀ z, Tendsto (fun r => blowup F x r z) (𝓝[>] (0 : ℝ)) (𝓝 (T z)))
    (J : ℕ) (hJ : 2 ≤ J) (p : ℝ≥0∞) (hp : p ≠ 0) :
    ∃ (h : Point D) (K : ℝ≥0∞), ‖h‖ = 1 ∧ 0 < K ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), K * ENNReal.ofReal (r ^ (1 + D / p.toReal)) ≤
        eLpNorm ((fwdDiff (r • h))^[J] F) p volume := by
  have hpR : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hTL (y z : Point D) : ‖T y - T z‖ ≤ M * ‖y - z‖ :=
    le_of_tendsto ((hT y).sub (hT z)).norm (hpR.mono (fun _ hr => blowup_lipschitz hLip x hr y z))
  obtain ⟨h, z, hz⟩ := exists_diff_ne_zero hTL hHom hNonlin J hJ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  have hh : h ≠ 0 := by
    rintro rfl
    exact hz (by simp [iterate_succ_apply', fwdDiff])
  let H := ‖h‖
  have hH : 0 < H := norm_pos_iff.mpr hh
  let u := H⁻¹ • h
  let w := H⁻¹ • z
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le), inv_mul_cancel₀ hH.ne']
  have hzT : T 0 = 0 := by simpa using hHom 0 le_rfl z
  have htB : blowup T 0 H = T := by
    funext y
    simp [blowup, hzT, hHom _ hH.le, smul_smul, inv_mul_cancel₀ hH.ne']
  have hscale (v : Point D) : H • H⁻¹ • v = v := by
    rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
  have hw : ((fwdDiff u)^[j + 1] T) w ≠ 0 := by
    intro hzero
    rw [← htB, diff_blowup] at hzero
    dsimp only [u, w] at hzero
    rw [hscale, hscale, zero_add] at hzero
    exact hz ((smul_eq_zero.mp hzero).resolve_left (inv_ne_zero hH.ne'))
  let ε := ‖((fwdDiff u)^[j + 1] T) w‖ / 4
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (norm_pos_iff.mpr hw) (by norm_num)
  let δ := ε / (|2 ^ (j + 1) * M| + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let K := ENNReal.ofReal ε * volume (ball (0 : Point D) δ) ^ (1 / p.toReal)
  have hK : 0 < K := by
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hε).ne'
      ((ENNReal.rpow_pos_of_nonneg (measure_ball_pos volume _ hδ) (by positivity)).ne')
  refine ⟨u, K, hu, hK, ?_⟩
  have hv := (tendsto_diff_blowup hT u (j + 1) w).norm
  have hv' : ∀ᶠ r in 𝓝[>] (0 : ℝ), 3 * ε < ‖((fwdDiff u)^[j + 1] (blowup F x r)) w‖ :=
    hv.eventually_const_lt (by dsimp only [ε]; linarith [norm_pos_iff.mpr hw])
  filter_upwards [hpR, hv'] with r hr hvr
  let g := (fwdDiff u)^[j + 1] (blowup F x r)
  have hgb (v : Point D) (hv : v ∈ ball w δ) : ε ≤ ‖g v‖ := by
    have hdist : ‖v - w‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hv
    have hd := diff_lipschitz (blowup_lipschitz hLip x hr) u (j + 1) w v
    rw [norm_sub_rev w v] at hd
    have hd' : ‖g w - g v‖ ≤ ε := calc
      _ ≤ (|2 ^ (j + 1) * M| + 1) * δ := hd.trans (by gcongr; linarith [le_abs_self (2 ^ (j + 1) * M)])
      _ = _ := by dsimp [δ]; field_simp
    have hh := norm_sub_le (g w - g v) (-g v)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hh
    change 3 * ε < ‖g w‖ at hvr
    linarith
  let f := (fwdDiff (r • u))^[j + 1] F
  apply ball_lower (a := x + r • w) hp hδ hε hr
  intro y hy
  let v := r⁻¹ • (y - x)
  have hyv : x + r • v = y := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hvw : r • (v - w) = y - (x + r • w) := by
    rw [smul_sub, ← hyv]
    abel
  have hvr' : v ∈ ball w δ := by
    have hy' := hy
    rw [mem_ball, dist_eq_norm, ← hvw, norm_smul, Real.norm_of_nonneg hr.le] at hy'
    rw [mem_ball, dist_eq_norm]
    exact lt_of_mul_lt_mul_left hy' hr.le
  have hvg : g v = r⁻¹ • f y := by
    dsimp only [g, f]
    rw [diff_blowup]
    simp only [hyv]
  have hvb := hgb v hvr'
  rw [hvg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hvb
  rwa [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm] at hvb

private theorem lintegral_inv_Ioo_top {b : ℝ} (hb : 0 < b) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal t⁻¹ = ⊤ := by
  by_contra h
  have hpos : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) b)] fun t : ℝ => t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.mpr ht.1.le
  have hf : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 b) :=
    ⟨measurable_id.inv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr hf
  rw [intervalIntegrable_inv_iff, uIcc_of_le hb.le] at hi
  exact hi.elim hb.ne (fun hn => hn ⟨le_rfl, hb.le⟩)

omit [NormedSpace ℝ V] in
theorem besov_exclusions {F : Point D → V} {J : ℕ} {p : ℝ≥0∞}
    {h : Point D} {K : ℝ≥0∞} (hh : ‖h‖ = 1) (hK : 0 < K)
    (hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), K * ENNReal.ofReal (r ^ (1 + D / p.toReal)) ≤
      eLpNorm ((fwdDiff (r • h))^[J] F) p volume) :
    ¬ Tendsto (fun h : Point D => eLpNorm ((fwdDiff h)^[J] F) p volume /
        ENNReal.ofReal (‖h‖ ^ (1 + D / p.toReal))) (𝓝[≠] 0) (𝓝 0) ∧
      ∀ q : ℝ, 0 < q → ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t⁻¹ * (⨆ h ∈ Metric.closedBall (0 : Point D) t,
        eLpNorm ((fwdDiff h)^[J] F) p volume / ENNReal.ofReal (t ^ (1 + D / p.toReal))) ^ q = ⊤ := by
  let β : ℝ := 1 + D / p.toReal
  let l := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ r in l, 0 < r := self_mem_nhdsWithin
  have hnorm (r : ℝ) (hr : 0 < r) : ‖r • h‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hh, mul_one]
  have hrat (r : ℝ) (hr : 0 < r)
      (hb : K * ENNReal.ofReal (r ^ β) ≤ eLpNorm ((fwdDiff (r • h))^[J] F) p volume) :
      K ≤ eLpNorm ((fwdDiff (r • h))^[J] F) p volume / ENNReal.ofReal (r ^ β) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr hb
  constructor
  · intro ht
    have hcomp : Tendsto (fun r : ℝ => r • h) l (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun r : ℝ => r • h) := continuous_id.smul continuous_const
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [hpos] with r hr
        exact show r • h ≠ 0 from norm_pos_iff.mp (by rw [hnorm r hr]; exact hr)
    refine hK.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds (ht.comp hcomp) ?_)
    filter_upwards [hpos, hlow] with r hr hL
    simpa only [comp_apply, hnorm r hr] using hrat r hr hL
  · intro q hq
    obtain ⟨b, hb, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlow
    let d := min b 1
    have hd : 0 < d := lt_min hb one_pos
    have hsub : Ioo 0 d ⊆ Ioo 0 (1 : ℝ) := Ioo_subset_Ioo le_rfl (min_le_right _ _)
    have hc (t : ℝ) (ht : t ∈ Ioo 0 d) :
        K ≤ ⨆ u ∈ closedBall (0 : Point D) t,
          eLpNorm ((fwdDiff u)^[J] F) p volume / ENNReal.ofReal (t ^ β) := by
      have ht' : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      have hu : t • h ∈ closedBall (0 : Point D) t := by
        rw [mem_closedBall_zero_iff, hnorm t ht.1]
      exact (hrat t ht.1 (hbound ht')).trans (le_iSup₂ (f := fun u _ =>
        eLpNorm ((fwdDiff u)^[J] F) p volume / ENNReal.ofReal (t ^ β)) _ hu)
    apply top_unique
    calc
      ⊤ = ∫⁻ t in Ioo (0 : ℝ) d, K ^ q * ENNReal.ofReal t⁻¹ := by
        have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
        rw [lintegral_const_mul _ hm, lintegral_inv_Ioo_top hd,
          ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg hK hq.le).ne']
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) d, ENNReal.ofReal t⁻¹ * (⨆ u ∈ closedBall (0 : Point D) t,
        eLpNorm ((fwdDiff u)^[J] F) p volume / ENNReal.ofReal (t ^ β)) ^ q := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro t ht
          rw [mul_comm (K ^ q)]
          gcongr
          exact hc t ht
      _ ≤ _ := lintegral_mono_set hsub

end BoundaryLayers.SpacesSharp
