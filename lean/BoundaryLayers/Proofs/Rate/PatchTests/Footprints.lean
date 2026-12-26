/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Main
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Cap summation over projected footprints in PROOF §6.4.
The bound replaces the kernel estimate in AKMP L1611–1626. -/

open MeasureTheory Set Metric Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.RatePatchFootprints

variable {d : ℕ}

public theorem patchReference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  left
  refine ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · simp [EqOn]
public theorem patchOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨f, hf, he, _⟩ := Ω.definingFunction
  rw [he]
  exact isOpen_lt hf.continuous continuous_const
private theorem patchCapSubsetStrip (Ω : Domain d) {p : Point d}
    (hp : p ∈ boundary Ω) (r : ℝ) :
    Ω.interior ∩ ball p r ⊆ boundaryStrip Ω.interior r := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  calc
    infEDist x (frontier Ω.interior) ≤ edist x p := infEDist_le_edist_of_mem hp
    _ = ENNReal.ofReal (dist x p) := edist_dist _ _
    _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hx.2)).mpr hx.2

/-- A cap of radius r has projected footprint in the ball of radius 2r
about its quadrature center. AKMP L1611–1626, with the collar in PROOF §6.4. -/
private theorem patchFootprint (Ω : Domain d) {p y : Point d} {t r : ℝ}
    (hy : y ∈ boundary Ω) (ht : 0 ≤ t) (htr : t < r)
    (hytr : collarPoint Ω.normal y t ∈ ball p r) :
    y ∈ ball p (2 * r) := by
  have hn := Ω.definingFunction.choose_spec.2.2 y hy |>.2.1
  have he : dist y (collarPoint Ω.normal y t) = t := by
    rw [dist_eq_norm, collarPoint, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, hn, mul_one]
  have hi := dist_triangle y (collarPoint Ω.normal y t) p
  rw [he] at hi
  have hj := mem_ball.mp hytr
  exact mem_ball.mpr (by linarith)
private theorem patchCapIntegral {V : Type*} [NormedAddCommGroup V]
    (Ω : Domain d) {ρ σ C : ℝ} {J : Point d × ℝ → ℝ}
    (hJ : Measurable J)
    (hupper : ∀ yt ∈ boundary Ω ×ˢ Ioo 0 ρ, J yt ≤ C)
    (hmap : ∀ r : ℝ, 0 < r → r ≤ ρ →
      let μ := (surface Ω).prod (volume.restrict (Ioo 0 r))
      AEMeasurable (fun yt : Point d × ℝ => collarPoint Ω.normal yt.1 yt.2) μ ∧
      Measure.map (fun yt : Point d × ℝ => collarPoint Ω.normal yt.1 yt.2)
        (μ.withDensity (fun yt => ENNReal.ofReal (J yt))) =
        volume.restrict (boundaryStrip Ω.interior r))
    (v : Point d → V) (hv : MemLp v 2 (bulk Ω)) (R : Point d → ℝ)
    (hR : Integrable R (surface Ω))
    (hray : ∀ y ∈ boundary Ω, ∀ t ∈ Icc 0 σ, ‖v (collarPoint Ω.normal y t)‖ ^ 2 ≤ R y)
    {p : Point d} (hp : p ∈ boundary Ω) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hrσ : r ≤ σ) :
    (∫⁻ z in Ω.interior ∩ ball p r, ENNReal.ofReal (‖v z‖ ^ 2)) ≤
      ENNReal.ofReal C * ENNReal.ofReal r *
        ∫⁻ y in ball p (2 * r), ENNReal.ofReal (R y) ∂surface Ω := by
  let U := Ω.interior ∩ ball p r
  let G := U.indicator (fun z => ENNReal.ofReal (‖v z‖ ^ 2))
  let T := ball p (2 * r)
  let S := T.indicator (fun y => ENNReal.ofReal (R y))
  let μ := (surface Ω).prod (volume.restrict (Ioo 0 r))
  let Φ := fun yt : Point d × ℝ => collarPoint Ω.normal yt.1 yt.2
  let w := fun yt => ENNReal.ofReal (J yt)
  have hΩ := patchOpen Ω
  have hU : MeasurableSet U := (hΩ.inter isOpen_ball).measurableSet
  have hsub := patchCapSubsetStrip Ω hp r
  obtain ⟨hΦ, hm⟩ := hmap r hr hrρ
  change AEMeasurable Φ μ at hΦ
  change Measure.map Φ (μ.withDensity w) = _ at hm
  have hv' := hv.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono_set _ (show boundaryStrip Ω.interior r ⊆ Ω.interior from fun _ h => h.1))
  have hG : AEMeasurable G (volume.restrict (boundaryStrip Ω.interior r)) :=
    (hv'.norm.aemeasurable.pow_const 2).ennreal_ofReal.indicator hU
  have hGw : AEMeasurable G (Measure.map Φ (μ.withDensity w)) := hm.symm ▸ hG
  have hΦw := hΦ.mono_ac (withDensity_absolutelyContinuous μ w)
  have hGS : ∀ᵐ yt ∂μ, w yt * G (Φ yt) ≤ S yt.1 * ENNReal.ofReal C := by
    have hmem : ∀ᵐ yt ∂μ, yt ∈ boundary Ω ×ˢ Ioo 0 r := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (isClosed_frontier.measurableSet.prod measurableSet_Ioo)).2
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact ⟨hy, ht⟩
    filter_upwards [hmem] with yt hyt
    by_cases hz : Φ yt ∈ U
    · have hyt' : yt.1 ∈ T := patchFootprint Ω hyt.1 hyt.2.1.le hyt.2.2 hz.2
      simp only [G, S, indicator_of_mem hz, indicator_of_mem hyt', w, Φ]
      rw [mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hray _ hyt.1 _ ⟨hyt.2.1.le,
        hyt.2.2.le.trans hrσ⟩)) (ENNReal.ofReal_le_ofReal (hupper _
        ⟨hyt.1, hyt.2.1, hyt.2.2.trans_le hrρ⟩))
    · simp [G, indicator_of_notMem hz]
  calc
    (∫⁻ z in U, ENNReal.ofReal (‖v z‖ ^ 2)) =
        ∫⁻ z, G z ∂volume.restrict (boundaryStrip Ω.interior r) := by
      rw [lintegral_indicator hU, Measure.restrict_restrict hU, inter_eq_left.mpr hsub]
    _ = ∫⁻ yt, w yt * G (Φ yt) ∂μ := by
      rw [← hm, lintegral_map' hGw hΦw]
      exact lintegral_withDensity_eq_lintegral_mul₀' (show AEMeasurable w μ from
        hJ.ennreal_ofReal.aemeasurable) (hGw.comp_aemeasurable hΦw)
    _ ≤ ∫⁻ yt, S yt.1 * ENNReal.ofReal C ∂μ := lintegral_mono_ae hGS
    _ = _ := by
      rw [lintegral_prod_mul (hR.aestronglyMeasurable.aemeasurable.ennreal_ofReal.indicator
        measurableSet_ball) aemeasurable_const, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ioo, sub_zero, lintegral_indicator measurableSet_ball]
      ac_rfl
public theorem patchExponent : exponent 2 = 2 := by norm_num [exponent]
private theorem patchNormCongr {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {v w : X → V} (h : v =ᵐ[μ] w) : normLp 2 μ v = normLp 2 μ w := by
  simp only [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae h]
public theorem patchNormSq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {v : X → V} (hv : MemLp v 2 μ) :
    normLp 2 μ v ^ 2 = ∫ z, ‖v z‖ ^ 2 ∂μ := by
  rw [normLp, patchExponent, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
    (by norm_num) hv.aestronglyMeasurable]
  norm_num [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num
private theorem patchRadiusPower (hd : 2 ≤ d) {r b : ℝ} (hr : 0 < r) :
    r ^ (d - 1) * (r ^ (-(d : ℝ) / 2) * b) ^ 2 = r⁻¹ * b ^ 2 := by
  rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast r (d - 1),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
    Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  rw [show (d : ℝ) - 1 + (-(d : ℝ) / 2) * (2 : ℕ) = -1 by push_cast; ring,
    Real.rpow_neg_one]
open Classical in
private theorem patchFootprintSum (Ω : Domain d)
    (S : Finset (Point d)) (r : Point d → ℝ) (B : ℕ)
    (hB : ∀ y, (S.filter fun x => y ∈ ball x (2 * r x)).card ≤ B)
    {R : Point d → ℝ} (hR : Integrable R (surface Ω)) (hRn : 0 ≤ᵐ[surface Ω] R) :
    (∑ x ∈ S, ∫ y in ball x (2 * r x), R y ∂surface Ω) ≤ B * ∫ y, R y ∂surface Ω := by
  classical
  simp_rw [← integral_indicator measurableSet_ball]
  rw [← integral_finsetSum _ (fun _ _ => hR.indicator measurableSet_ball), ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ (fun _ _ => hR.indicator measurableSet_ball))
    (hR.const_mul B) ?_
  filter_upwards [hRn] with y hy
  simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB y) hy
private theorem patchBoundedRepresentative {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Ω : Domain d) {v : Point d → V}
    (hv : SmoothNear (closure Ω.interior) v) :
    ∃ w : Point d → V, SmoothNear (closure Ω.interior) w ∧
      EqOn w v (closure Ω.interior) ∧ EqOn (fderiv ℝ w) (fderiv ℝ v) (closure Ω.interior) ∧
      ∃ K : ℝ, ∀ y, ‖w y‖ ≤ K := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  obtain ⟨W, hW, hΩ, hWU, hc⟩ := exists_open_between_and_isCompact_closure
    Ω.bounded.isCompact_closure hU hsub
  let w := W.indicator v
  have he : EqOn w v W := fun _ hx => indicator_of_mem hx _
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (hv.continuousOn.mono hWU)
  refine ⟨w, ⟨W, hW, hΩ, (hv.mono (subset_closure.trans hWU)).congr he⟩,
    he.mono hΩ, ?_, max K 0, ?_⟩
  · intro x hx
    have hh : w =ᶠ[𝓝 x] v := Filter.mem_of_superset (hW.mem_nhds (hΩ hx)) he
    exact hh.fderiv_eq
  · intro x
    by_cases hx : x ∈ W
    · rw [he hx]
      exact (hK _ (subset_closure hx)).trans (le_max_left _ _)
    · simp [w, indicator_of_notMem hx]
open Classical in
/-- Summation uses only the supplied multiplicity about the quadrature centers. -/
public theorem patchCapSum (ray : CollarRayTrace.Stmt) (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (v : Point d → V), SmoothNear (closure Ω.interior) v →
      ∀ (S : Finset (Point d)) (r : Point d → ℝ) (B : ℕ),
      (∀ x ∈ S, x ∈ boundary Ω ∧ 0 < r x ∧ r x ≤ δ) →
      (∀ y, (S.filter fun x => y ∈ ball x (2 * r x)).card ≤ B) →
      (∑ x ∈ S, r x ^ (d - 1) *
        (r x ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (Ω.interior ∩ ball x (r x))) v) ^ 2)
        ≤ K * B * (normLp 2 (bulk Ω) v ^ 2 + normLp 2 (bulk Ω) (fderiv ℝ v) ^ 2) := by
  classical
  obtain ⟨ρ, c, C, hρ, hρ1, hc, hcC, hcollar⟩ := DomainCollar.proof Ω hd
  obtain ⟨J, hJ, hJbounds, _, _, _, hmap⟩ := hcollar _ _ (patchReference Ω)
  obtain ⟨σ, hσ, A, hA, hray⟩ := ray Ω hd
  refine ⟨min ρ σ, C * A, lt_min hρ hσ, (min_le_left _ _).trans hρ1,
    mul_pos (hc.trans_le hcC) hA, ?_⟩
  intro V _ _ _ v hv S r B hS hB
  obtain ⟨w, hw, he, hde, K, hK⟩ := patchBoundedRepresentative Ω hv
  let R := fun y => sSup ((fun t => ‖w (collarPoint Ω.normal y t)‖ ^ 2) '' Icc 0 σ)
  obtain ⟨hwm, _, hR, hest⟩ := hray w hw
  change Integrable R (surface Ω) at hR
  change (∫ y, R y ∂surface Ω) ≤ _ at hest
  have hrayle (y : Point d) (t : ℝ) (ht : t ∈ Icc 0 σ) :
      ‖w (collarPoint Ω.normal y t)‖ ^ 2 ≤ R y := by
    have hb : BddAbove ((fun a => ‖w (collarPoint Ω.normal y a)‖ ^ 2) '' Icc 0 σ) := by
      refine ⟨K ^ 2, ?_⟩
      rintro _ ⟨a, _, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hK _) 2
    exact le_csSup hb (mem_image_of_mem _ ht)
  have hRn : ∀ y, 0 ≤ R y := fun y =>
    (sq_nonneg _).trans (hrayle y 0 ⟨le_rfl, hσ.le⟩)
  have hΩ := patchOpen Ω
  have he' : w =ᵐ[bulk Ω] v :=
    (ae_restrict_mem hΩ.measurableSet).mono fun _ hx => he (subset_closure hx)
  have hde' : fderiv ℝ w =ᵐ[bulk Ω] fderiv ℝ v :=
    (ae_restrict_mem hΩ.measurableSet).mono fun _ hx => hde (subset_closure hx)
  have hpoint (x : Point d) (hx : x ∈ S) :
      r x ^ (d - 1) *
          (r x ^ (-(d : ℝ) / 2) * normLp 2 (volume.restrict (Ω.interior ∩ ball x (r x))) v) ^ 2
        ≤ C * ∫ y in ball x (2 * r x), R y ∂surface Ω := by
    obtain ⟨hxb, hxr, hxrδ⟩ := hS x hx
    let ν := volume.restrict (Ω.interior ∩ ball x (r x))
    have hν : ν ≤ bulk Ω := Measure.restrict_mono_set _ inter_subset_left
    have hwl := hwm.mono_measure hν
    have hn : normLp 2 ν v = normLp 2 ν w :=
      patchNormCongr ((he'.filter_mono (ae_mono hν)).symm)
    have hi := patchCapIntegral Ω hJ (fun yt hyt => (hJbounds yt hyt).2) hmap
      w hwm R hR (fun y _ t ht => hrayle y t ht) hxb hxr
      (hxrδ.trans (min_le_left _ _)) (hxrδ.trans (min_le_right _ _))
    have hwi : Integrable (fun y => ‖w y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm hwl.aestronglyMeasurable).mp hwl
    have hR' := hR.integrableOn (s := ball x (2 * r x))
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hR' (ae_of_all _ hRn),
      ← ENNReal.ofReal_mul (hc.trans_le hcC).le, ← ENNReal.ofReal_mul
        (mul_nonneg (hc.trans_le hcC).le hxr.le)] at hi
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (hc.trans_le hcC).le hxr.le) (integral_nonneg hRn))).mp hi
    change r x ^ (d - 1) * (r x ^ (-(d : ℝ) / 2) * normLp 2 ν v) ^ 2 ≤ _
    rw [patchRadiusPower hd hxr, hn, patchNormSq hwl, ← div_eq_inv_mul, div_le_iff₀ hxr]
    exact hreal.trans_eq (by ring)
  calc
    _ ≤ ∑ x ∈ S, C * ∫ y in ball x (2 * r x), R y ∂surface Ω :=
      Finset.sum_le_sum hpoint
    _ ≤ C * (B * ∫ y, R y ∂surface Ω) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (patchFootprintSum Ω S r B hB hR (ae_of_all _ hRn))
        (hc.trans_le hcC).le
    _ ≤ C * (B * (A * (normLp 2 (bulk Ω) w ^ 2 +
        normLp 2 (bulk Ω) (fderiv ℝ w) ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hest (Nat.cast_nonneg _))
        (hc.trans_le hcC).le
    _ = _ := by
      rw [show normLp 2 (bulk Ω) w = normLp 2 (bulk Ω) v from patchNormCongr he',
        show normLp 2 (bulk Ω) (fderiv ℝ w) = normLp 2 (bulk Ω) (fderiv ℝ v) from
          patchNormCongr hde']
      ring
open Classical in
public theorem patchMassSum (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ K > 0, ∀ (S : Finset (Point d)) (r : Point d → ℝ) (B : ℕ),
      (∀ x ∈ S, x ∈ boundary Ω ∧ 0 < r x ∧ r x ≤ 1) →
      (∀ y, (S.filter fun x => y ∈ ball x (2 * r x)).card ≤ B) →
      (∑ x ∈ S, r x ^ (d - 1)) ≤ K * B := by
  classical
  obtain ⟨_, _, hball⟩ := RatePatchGeometry.surface_ball_bound Ω hd
  let := RatePatchGeometry.surface_finite Ω hball
  obtain ⟨c, hc, hc'⟩ := DioSurfaceBallLower.proof hd Ω
  refine ⟨((surface Ω).real univ + 1) / c, div_pos (by positivity) hc, ?_⟩
  intro S r B hS hB
  have hball (x : Point d) (hx : x ∈ S) :
      c * r x ^ (d - 1) ≤ ∫ _ in ball x (2 * r x), (1 : ℝ) ∂surface Ω := by
    obtain ⟨hb, hr, hr₁⟩ := hS x hx
    have hlow := hc' x hb (2 * r x) (by positivity)
    have hpow := pow_le_pow_left₀ hr.le (le_min (show r x ≤ 2 * r x by linarith) hr₁) (d - 1)
    have h := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hc.le)).trans hlow
    simpa [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hc.le (pow_nonneg hr.le _))]
      using ENNReal.toReal_mono (measure_ne_top _ _) h
  have hs := Finset.sum_le_sum hball
  rw [← Finset.mul_sum] at hs
  have h := hs.trans (patchFootprintSum Ω S r B hB (integrable_const (1 : ℝ))
    (ae_of_all _ fun _ => zero_le_one))
  rw [integral_const] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [Nat.cast_nonneg (α := ℝ) B]

end BoundaryLayers.RatePatchFootprints
