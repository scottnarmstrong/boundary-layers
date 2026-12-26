/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

import BoundaryLayers.Statements.Found.FlatRegularity
import BoundaryLayers.Statements.Found.Density
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Tangential translations and the distributional limit of their quotients.
SZ16 L956–962 and PROOF §1.3. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {q d m : ℕ}

/-- Every real displacement in an admissible direction preserves the flat region. -/
private theorem flat_mem_shift (flat : Bool) (a : Fin (q + 1))
    (ha : FlatShift q flat a) (h : ℝ) (x : Point (q + 1)) :
    x + h • basis a ∈ flatRegion q flat ↔ x ∈ flatRegion q flat := by
  cases flat with
  | true => simp [flatRegion]
  | false =>
    have ha' : a ≠ Fin.last q := ha.resolve_left Bool.false_ne_true
    simp [flatRegion, basis, EuclideanSpace.single, ha'.symm]

private def difference {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : Point d) (h : ℝ) (u : Point d → E) : Point d → E :=
  fun x => h⁻¹ • (u (x + h • e) - u x)

private theorem difference_indicator {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set (Point d)} {e : Point d} {h : ℝ} (u : Point d → E)
    (hshift : ∀ x, x + h • e ∈ D ↔ x ∈ D) :
    difference e h (D.indicator u) = D.indicator (difference e h u) := by
  funext x
  by_cases hx : x ∈ D
  · simp [difference, hx, (hshift x).2 hx]
  · have hz := mt (hshift x).1 hx
    simp [difference, hx, hz]

private theorem memLp_translate {E : Type*} [NormedAddCommGroup E]
    {u : Point d → E} (hu : MemLp u 2 volume) (z : Point d) :
    MemLp (fun x => u (x + z)) 2 volume :=
  hu.comp_measurePreserving (measurePreserving_add_right volume z)

private theorem difference_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hu : MemLp u 2 volume) (e : Point d) (h : ℝ) :
    MemLp (difference e h u) 2 volume :=
  ((memLp_translate hu (h • e)).sub hu).const_smul h⁻¹

private theorem flat_inner_integrable_two {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem pairing_translate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v : Point d → E) (z : Point d) :
    (∫ x, inner ℝ (w (x + z)) (v x)) =
      ∫ x, inner ℝ (w x) (v (x - z)) := by
  have hh := (measurePreserving_add_right (volume : Measure (Point d)) z).integral_comp
    (measurableEmbedding_addRight z) (fun x => inner ℝ (w x) (v (x - z)))
  simpa only [Function.comp_apply, add_sub_cancel_right] using hh

private theorem pairing_difference {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w v : Point d → E}
    (hw : MemLp w 2 volume) (hv : MemLp v 2 volume) (e : Point d) (h : ℝ) :
    (∫ x, inner ℝ (difference e h w x) (v x)) =
      h⁻¹ * ((∫ x, inner ℝ (w x) (v (x - h • e))) - ∫ x, inner ℝ (w x) (v x)) := by
  simp only [difference, real_inner_smul_left, inner_sub_left, integral_const_mul]
  rw [integral_sub (flat_inner_integrable_two (memLp_translate hw _) hv) (flat_inner_integrable_two hw hv)]
  rw [pairing_translate]

private theorem smooth_test_curve {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w v : Point d → E} (hw : Integrable w volume)
    (hv : ContDiff ℝ ∞ v) (hvcomp : HasCompactSupport v) (e : Point d) (h : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, inner ℝ (w x) (v (x - t • e)))
      (-(∫ x, inner ℝ (w x) (fderiv ℝ v (x - h • e) e))) h := by
  let F := fun (t : ℝ) x => inner ℝ (w x) (v (x - t • e))
  let F' := fun (t : ℝ) x => -inner ℝ (w x) (fderiv ℝ v (x - t • e) e)
  let dv := fun x => fderiv ℝ v x e
  have hdc : Continuous dv := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (hvcomp.image_of_continuousOn hdc.continuousOn).isBounded.exists_norm_le
  have hder (x : Point d) : ‖dv x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport v
    · exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · simp [dv, fderiv_of_notMem_tsupport ℝ hx]
  have hFdiff (x : Point d) (t : ℝ) : HasDerivAt (fun y => F y x) (F' t x) t := by
    have hlin : HasDerivAt (fun y : ℝ => x - y • e) (-e) t :=
      by simpa using ((hasDerivAt_id t).smul_const e).const_sub x
    have hd := (hv.differentiable (by simp) (x - t • e)).hasFDerivAt.comp_hasDerivAt t hlin
    simpa [F, F'] using HasDerivAt.inner ℝ (hasDerivAt_const t (w x)) hd
  have hFmeas (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    hw.aestronglyMeasurable.inner
      (hv.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hFdmeas : AEStronglyMeasurable (F' h) volume :=
    (hw.aestronglyMeasurable.inner
      (hdc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).neg
  obtain ⟨C₀, hC₀⟩ := (hvcomp.image_of_continuousOn hv.continuous.continuousOn).isBounded.exists_norm_le
  have hFint : Integrable (F h) volume := by
    refine (hw.norm.mul_const (max C₀ 0)).mono' (hFmeas h) (.of_forall fun x => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    by_cases hx : x - h • e ∈ tsupport v
    · exact (hC₀ _ ⟨_, hx, rfl⟩).trans (le_max_left _ _)
    · have hz : v (x - h • e) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      rw [hz, norm_zero]; exact le_max_right _ _
  obtain ⟨_, hdiff⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (bound := fun x => ‖w x‖ * max C 0) univ_mem (.of_forall hFmeas) hFint
    hFdmeas (.of_forall fun x t _ => by
      simp only [F', norm_neg]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hder _) (norm_nonneg _)))
    (hw.norm.mul_const _) (.of_forall fun x t _ => hFdiff x t)
  simpa [F, F', integral_neg] using hdiff

/-- Moving the difference to a compact smooth test gives the coordinate distribution. -/
private theorem difference_pairing_limit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w v : Point d → E} (hw : MemLp w 2 volume)
    (hw1 : Integrable w volume) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (e : Point d) :
    Tendsto (fun h : ℝ => ∫ x, inner ℝ (difference e h w x) (v x)) (𝓝[≠] 0)
      (𝓝 (-(∫ x, inner ℝ (w x) (fderiv ℝ v x e)))) := by
  have h := (smooth_test_curve hw1 hv hvc e 0).tendsto_slope
  simp only [zero_smul, sub_zero] at h
  apply h.congr'
  filter_upwards with t
  rw [pairing_difference hw (hv.continuous.memLp_of_hasCompactSupport hvc)]
  simp [slope, smul_eq_mul]

private theorem inner_integral_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {v w : X → E}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    |∫ x, inner ℝ (v x) (w x) ∂μ| ≤ normLp 2 μ v * normLp 2 μ w := by
  have h : inner ℝ (hv.toLp v) (hw.toLp w) = ∫ x, inner ℝ (v x) (w x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have h₂ : exponent 2 = 2 := by norm_num [exponent]
  simpa only [h, Real.norm_eq_abs, Lp.norm_toLp, normLp, ← toReal_eLpNorm, h₂] using
    (norm_inner_le_norm (𝕜 := ℝ) (hv.toLp v) (hw.toLp w))

private theorem shifted_ball {e x : Point d} {t r R : ℝ} (he : ‖e‖ = 1)
    (hx : x ∈ Metric.ball 0 r) (ht : |t| < R - r) : x + t • e ∈ Metric.ball 0 R := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  refine (norm_add_le x (t • e)).trans_lt ?_
  rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  linarith

private theorem coordinate_distribution_of_differences {q m : ℕ} {flat : Bool}
    {r R δ B : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R - r)
    {a : Fin (q + 1)} (ha : FlatShift q flat a) (w : Field (q + 1) m)
    (hw : MemLp w 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hb : ∀ t : ℝ, t ≠ 0 → |t| < δ →
      MemLp (difference (basis a) t w) 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) ∧
      normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) (difference (basis a) t w) ≤ B)
    (v : Field (q + 1) m) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hvs : tsupport v ⊆ Metric.ball 0 r) :
    |∫ x in flatRegion q flat ∩ Metric.ball 0 r, inner ℝ (w x) (derivCoord a v x)|
      ≤ B * normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) v := by
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 R
  let S := D ∩ Metric.ball 0 r
  let e := basis a
  let w₀ := K.indicator w
  have hD : MeasurableSet D := by
    cases flat
    · change MeasurableSet {x : Point (q + 1) | 0 < x (Fin.last q)}
      exact measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ _).measurable
    · simp [D, flatRegion]
  have hK : MeasurableSet K := hD.inter Metric.isOpen_ball.measurableSet
  have hS : MeasurableSet S := hD.inter Metric.isOpen_ball.measurableSet
  have he : ‖e‖ = 1 := by simp [e, basis]
  have hRr : r < R := by linarith
  have hSK : S ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hRr.le)
  have hbK : Bornology.IsBounded K := Metric.isBounded_ball.subset inter_subset_right
  have hvol : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hbK.measure_lt_top (μ := volume)⟩
  have hw₀ : MemLp w₀ 2 volume := (memLp_indicator_iff_restrict hK).2 hw
  have hw₁ : Integrable w₀ volume := (integrable_indicator_iff hK).2 (hw.integrable (by norm_num))
  have ht := difference_pairing_limit hw₀ hw₁ hv hvc e
  have hinter : (∫ x, inner ℝ (w₀ x) (fderiv ℝ v x e)) =
      ∫ x in S, inner ℝ (w x) (derivCoord a v x) := by
    have hf : (fun x => inner ℝ (w₀ x) (fderiv ℝ v x e)) =
        S.indicator (fun x => inner ℝ (w x) (derivCoord a v x)) := by
      funext x
      by_cases hxs : x ∈ S
      · simp [w₀, hSK hxs, hxs, e, derivCoord]
      · by_cases hxk : x ∈ K
        · have hvx : x ∉ tsupport v := fun hxv => hxs ⟨hxk.1, hvs hxv⟩
          simp [w₀, hxk, hxs, e, fderiv_of_notMem_tsupport ℝ hvx]
        · simp [w₀, hxk, hxs]
    rw [hf, integral_indicator hS]
  rw [hinter] at ht
  have ht' := ht.abs
  rw [abs_neg] at ht'
  apply le_of_tendsto ht'
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < δ :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht htn
  have ht0 : t ≠ 0 := htn
  have hshift (x : Point (q + 1)) (hx : x ∈ S) : x + t • e ∈ K :=
    ⟨(flat_mem_shift flat a ha t x).2 hx.1, shifted_ball he hx.2 (ht.trans_le hδR)⟩
  have heq : (fun x => inner ℝ (difference e t w₀ x) (v x)) =
      S.indicator (fun x => inner ℝ (difference e t w x) (v x)) := by
    funext x
    by_cases hxs : x ∈ S
    · simp [difference, w₀, hSK hxs, hshift x hxs, hxs]
    · by_cases hxd : x ∈ D
      · have hvx : v x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp (fun hx => hxs ⟨hxd, hvs hx⟩)).eq_of_nhds
        simp [hxs, hvx]
      · have hn : x ∉ K := fun hx => hxd hx.1
        have hn' : x + t • e ∉ K := fun hx => hxd ((flat_mem_shift flat a ha t x).1 hx.1)
        simp [difference, w₀, hn, hn', hxs]
  rw [heq, integral_indicator hS]
  exact (inner_integral_bound (hb t ht0 ht).1 (hv.continuous.memLp_of_hasCompactSupport hvc)).trans
    (mul_le_mul_of_nonneg_right (hb t ht0 ht).2 lpNorm_nonneg)

private theorem flat_norm_toLp_two {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = normLp 2 μ f := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]]

private theorem compact_duality_bound (hdensity : CompactTestDensity.Stmt)
    {S : Set (Point d)} (hS : IsOpen S) (hne : S.Nonempty) (hSb : Bornology.IsBounded S)
    {w : Field d m} (hw : MemLp w 2 (volume.restrict S)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : Field d m, EnergyTest .dirichlet S v →
      |∫ x in S, inner ℝ (w x) (v x)| ≤ B * normLp 2 (volume.restrict S) v) :
    normLp 2 (volume.restrict S) w ≤ B := by
  let μ := volume.restrict S
  obtain ⟨v, hv, ht⟩ := hdensity S hS hne hSb false w hw (by simp)
  let u := hw.toLp w
  let g := fun j => (hv j).2.1.toLp (v j)
  have htg : Tendsto g atTop (𝓝 u) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    convert ht using 1
    funext j
    change ‖(hv j).2.1.toLp (v j) - hw.toLp w‖ = _
    rw [← MemLp.toLp_sub, flat_norm_toLp_two]
  have hbound (j : ℕ) : |inner ℝ u (g j)| ≤ B * ‖g j‖ := by
    rw [show inner ℝ u (g j) = ∫ x in S, inner ℝ (w x) (v j x) by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw.coeFn_toLp, (hv j).2.1.coeFn_toLp] with x hx hy
      change inner ℝ (hw.toLp w x) ((hv j).2.1.toLp (v j) x) = _
      rw [hx, hy]]
    exact (h (v j) (hv j).1).trans_eq (congrArg (B * ·) (flat_norm_toLp_two (hv j).2.1).symm)
  have hu : |inner ℝ u u| ≤ B * ‖u‖ :=
    le_of_tendsto_of_tendsto (((continuous_const.inner continuous_id').continuousAt.tendsto.comp htg).abs)
      (htg.norm.const_mul B) (.of_forall hbound)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hu
  rw [← flat_norm_toLp_two hw]
  change ‖u‖ ≤ B
  by_cases he : ‖u‖ = 0
  · rw [he]; exact hB
  · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))).mp
    simpa only [pow_two, mul_comm] using hu

private theorem normLp_translate {E : Type*} [NormedAddCommGroup E]
    {v : Point d → E} (hv : MemLp v 2 volume) (z : Point d) :
    normLp 2 volume (fun x => v (x + z)) = normLp 2 volume v := by
  simp only [normLp, ← toReal_eLpNorm]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (measurePreserving_add_right volume z))

private theorem normLp_indicator {E : Type*} [NormedAddCommGroup E]
    {S : Set (Point d)} (hS : MeasurableSet S) (v : Point d → E) :
    normLp 2 volume (S.indicator v) = normLp 2 (volume.restrict S) v := by
  simp only [normLp, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hS]

private theorem test_translate_support {U : Set (Point d)} {v : Field d m}
    (z : Point d) (hv : tsupport v ⊆ U) :
    tsupport (fun x => v (x - z)) ⊆ (fun x => x - z) ⁻¹' U := by
  have hh : tsupport (fun x => v (x - z)) ⊆ (fun x => x - z) ⁻¹' tsupport v := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport v).preimage
      (continuous_id.sub continuous_const))
    exact subset_tsupport v (show x - z ∈ Function.support v from hx)
  exact hh.trans (preimage_mono hv)

private theorem pairing_indicator_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set (Point d)} (hS : MeasurableSet S) (v w : Point d → E) :
    (∫ x, inner ℝ (S.indicator w x) (v x)) = ∫ x in S, inner ℝ (w x) (v x) := by
  rw [← integral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

private theorem translate_deriv (v : Field d m) (z x : Point d) (a : Fin d) :
    derivCoord a (fun y => v (y - z)) x = derivCoord a v (x - z) := by
  simp [derivCoord, fderiv_comp_sub]

private def rowCLM (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun α : Fin m => PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (i, α)

private theorem row_norm_le (i : Fin d) (w : Vec (Fin d × Fin m)) : ‖rowCLM i w‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ α, w (i, α) ^ 2) ≤ ∑ j, ∑ α, w (j, α) ^ 2
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun α _ => sq_nonneg (w (j, α)))
    (Finset.mem_univ i)

private theorem weak_line_bound (hdensity : CompactTestDensity.Stmt)
    {q m : ℕ} {flat : Bool} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {a : Fin (q + 1)} (ha : FlatShift q flat a)
    {u : Field (q + 1) m} {W : FluxField (q + 1) m}
    (hweak : HasWeakGradientOn (flatRegion q flat ∩ Metric.ball 0 R) u W)
    {h : ℝ} (hh : h ≠ 0) (hhr : |h| < R - r) :
    MemLp (difference (basis a) h u) 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) ∧
    normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 r)) (difference (basis a) h u)
      ≤ normLp 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)) (fluxRow W a) := by
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 R
  let S := D ∩ Metric.ball 0 r
  let e := basis a
  let u₀ := K.indicator u
  let w := fluxRow W a
  let w₀ := K.indicator w
  have hD : IsOpen D := by
    cases flat
    · change IsOpen {x : Point (q + 1) | 0 < x (Fin.last q)}
      exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _)
    · simp [D, flatRegion]
  have hK : MeasurableSet K := (hD.inter Metric.isOpen_ball).measurableSet
  have hS : IsOpen S := hD.inter Metric.isOpen_ball
  have hsb : Bornology.IsBounded S := Metric.isBounded_ball.subset inter_subset_right
  have hne : S.Nonempty := by
    refine ⟨(r / 2) • basis (Fin.last q), ?_, ?_⟩
    · cases flat <;> simp [D, flatRegion, basis, EuclideanSpace.single, hr]
    · simp [Metric.mem_ball, norm_smul, basis, abs_of_pos hr, half_lt_self hr]
  have he : ‖e‖ = 1 := by simp [e, basis]
  have hSK : S ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)
  have hbK : Bornology.IsBounded K := Metric.isBounded_ball.subset inter_subset_right
  have hvol : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hbK.measure_lt_top (μ := volume)⟩
  have hu₀ : MemLp u₀ 2 volume := (memLp_indicator_iff_restrict hK).2 hweak.1
  have hu₁ : Integrable u₀ volume := (integrable_indicator_iff hK).2
    (hweak.1.integrable (by norm_num))
  have hw : MemLp w 2 (volume.restrict K) := (rowCLM a).comp_memLp' hweak.2.1
  have hw₀ : MemLp w₀ 2 volume := (memLp_indicator_iff_restrict hK).2 hw
  have hshift (t : ℝ) (ht : |t| < R - r) (x : Point (q + 1)) (hx : x ∈ S) :
      x + t • e ∈ K :=
    ⟨(flat_mem_shift flat a ha t x).2 hx.1, shifted_ball he hx.2 ht⟩
  have hdiffeq : EqOn (difference e h u₀) (difference e h u) S := by
    intro x hx
    simp [difference, u₀, hSK hx, hshift h hhr x hx]
  have hdiffLp : MemLp (difference e h u) 2 (volume.restrict S) :=
    ((difference_memLp hu₀ e h).mono_measure Measure.restrict_le_self).ae_eq
      ((ae_restrict_mem hS.measurableSet).mono hdiffeq)
  refine ⟨hdiffLp, ?_⟩
  apply compact_duality_bound hdensity hS hne hsb hdiffLp lpNorm_nonneg
  intro v hv
  let F := fun t : ℝ => ∫ x, inner ℝ (u₀ x) (v (x - t • e))
  let T := Ioo (-(R - r)) (R - r)
  have hvs := hv.2.2 rfl
  have hvt (t : ℝ) (ht : t ∈ T) : EnergyTest .dirichlet K (fun x => v (x - t • e)) := by
    have hc : ContDiff ℝ ∞ (fun x => x - t • e) := contDiff_id.sub contDiff_const
    have hkt : tsupport (fun x => v (x - t • e)) ⊆ K := by
      intro x hx
      have hx' := test_translate_support (t • e) hvs hx
      change x - t • e ∈ S at hx'
      simpa only [sub_add_cancel] using hshift t (abs_lt.mpr ht) (x - t • e) hx'
    exact ⟨hv.1.comp hc, hbK.isCompact_closure.of_isClosed_subset
      (isClosed_tsupport _) (hkt.trans subset_closure), fun _ => hkt⟩
  have hFD (t : ℝ) (ht : t ∈ T) :
      HasDerivAt F (∫ x, inner ℝ (w₀ x) (v (x - t • e))) t := by
    have hF := smooth_test_curve hu₁ hv.1 hv.2.1 e t
    have htest := (hweak.2.2 a _ (hvt t ht)).2.2
    simp only [translate_deriv] at htest
    have hvalue : -(∫ x, inner ℝ (u₀ x) (fderiv ℝ v (x - t • e) e)) =
        ∫ x, inner ℝ (w₀ x) (v (x - t • e)) := by
      change -(∫ x, inner ℝ (K.indicator u x) (derivCoord a v (x - t • e))) =
        ∫ x, inner ℝ (K.indicator w x) (v (x - t • e))
      rw [pairing_indicator_left hK, pairing_indicator_left hK, htest, neg_neg]
    rw [hvalue] at hF
    exact hF
  have hBound (t : ℝ) (ht : t ∈ T) :
      ‖deriv F t‖ ≤ normLp 2 (volume.restrict K) w * normLp 2 (volume.restrict S) v := by
    rw [(hFD t ht).deriv, Real.norm_eq_abs]
    have hv0 : S.indicator v = v := by
      funext x
      by_cases hx : x ∈ S
      · simp [hx]
      · have hvx : v x = 0 := (notMem_tsupport_iff_eventuallyEq.mp (fun hvx => hx (hvs hvx))).eq_of_nhds
        simp [hx, hvx]
    have hv₂ := hv.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hv.2.1
    have hh := inner_integral_bound hw₀ (memLp_translate hv₂ (-(t • e)))
    rw [normLp_translate hv₂, show normLp 2 volume w₀ = normLp 2 (volume.restrict K) w from
      normLp_indicator hK w, show normLp 2 volume v = normLp 2 (volume.restrict S) v from
      (congrArg (normLp 2 volume) hv0.symm).trans (normLp_indicator hS.measurableSet v)] at hh
    simpa only [sub_eq_add_neg] using hh
  have h0T : (0 : ℝ) ∈ T := ⟨neg_lt_zero.mpr (sub_pos.mpr hrR), sub_pos.mpr hrR⟩
  have hhT : h ∈ T := abs_lt.mp hhr
  have hM := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hFD t ht).differentiableAt) hBound (convex_Ioo _ _) h0T hhT
  have hpair : (∫ x in S, inner ℝ (difference e h u x) (v x)) =
      ∫ x, inner ℝ (difference e h u₀ x) (v x) := by
    have hg : (∫ x, inner ℝ (difference e h u₀ x) (v x)) =
        ∫ x in S, inner ℝ (difference e h u₀ x) (v x) := by
      simpa only [setIntegral_univ] using setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (μ := volume) (f := fun x => inner ℝ (difference e h u₀ x) (v x))
        MeasurableSet.univ (subset_univ S) (by
          intro x hx
          have hx' : v x = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp (fun hs => hx.2 (hvs hs))).eq_of_nhds
          simp [hx'])
    rw [hg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hS.measurableSet] with x hx
    rw [hdiffeq hx]
  rw [hpair, pairing_difference hu₀ (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)]
  have hf0 : F 0 = ∫ x, inner ℝ (u₀ x) (v x) := by simp [F]
  rw [← hf0]
  change |h⁻¹ * (F h - F 0)| ≤ _
  rw [abs_mul, abs_inv]
  calc
    _ ≤ |h|⁻¹ * ((normLp 2 (volume.restrict K) w * normLp 2 (volume.restrict S) v) * |h|) :=
      mul_le_mul_of_nonneg_left (by simpa using hM) (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by
      change |h|⁻¹ * ((normLp 2 (volume.restrict K) w * normLp 2 (volume.restrict S) v) * |h|) =
        normLp 2 (volume.restrict K) w * normLp 2 (volume.restrict S) v
      rw [mul_comm (_ * _) |h|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]

private theorem local_difference_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S K : Set (Point d)} (hS : MeasurableSet S) (hK : MeasurableSet K)
    (hSK : S ⊆ K) {e : Point d} {h : ℝ} (ht : ∀ x ∈ S, x + h • e ∈ K)
    {u : Point d → E} (hu : MemLp u 2 (volume.restrict K)) :
    MemLp (difference e h u) 2 (volume.restrict S) := by
  have hu₀ := (memLp_indicator_iff_restrict hK).2 hu
  refine ((difference_memLp hu₀ e h).mono_measure Measure.restrict_le_self).ae_eq ?_
  filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
  simp [difference, hSK hx, ht x hx]

private theorem local_difference_pairing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S K : Set (Point d)} (hS : MeasurableSet S) (hK : MeasurableSet K)
    (hSK : S ⊆ K) {e : Point d} {h : ℝ} (ht : ∀ x ∈ S, x + h • e ∈ K)
    {u v : Point d → E} (hu : MemLp u 2 (volume.restrict K)) (hv : MemLp v 2 volume)
    (hvs : tsupport v ⊆ S) :
    (∫ x in S, inner ℝ (difference e h u x) (v x)) =
      h⁻¹ * ((∫ x in K, inner ℝ (u x) (v (x - h • e))) - ∫ x in K, inner ℝ (u x) (v x)) := by
  let U := K.indicator u
  have heq : (fun x => inner ℝ (difference e h U x) (v x)) =
      S.indicator (fun x => inner ℝ (difference e h u x) (v x)) := by
    funext x
    by_cases hx : x ∈ S
    · simp [difference, U, hx, hSK hx, ht x hx]
    · have hvx : v x = 0 := (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hvs h))).eq_of_nhds
      simp [hx, hvx]
  have hu₀ : MemLp U 2 volume := (memLp_indicator_iff_restrict hK).2 hu
  have he := pairing_difference hu₀ hv e h
  rw [heq, integral_indicator hS] at he
  change _ = h⁻¹ * ((∫ x, inner ℝ (K.indicator u x) (v (x - h • e))) -
      ∫ x, inner ℝ (K.indicator u x) (v x)) at he
  rwa [pairing_indicator_left hK (fun x => v (x - h • e)) u, pairing_indicator_left hK v u] at he

private theorem support_deriv_coord (v : Field d m) (i : Fin d) :
    tsupport (derivCoord i v) ⊆ tsupport v := by
  refine closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  by_contra h
  exact hx (by simp [derivCoord, fderiv_of_notMem_tsupport ℝ h])

private theorem weak_difference {S K : Set (Point d)} (hS : MeasurableSet S)
    (hK : MeasurableSet K) (hSK : S ⊆ K) {e : Point d} {h : ℝ} (ht : ∀ x ∈ S, x + h • e ∈ K)
    {u : Field d m} {W : FluxField d m} (hw : HasWeakGradientOn K u W) :
    HasWeakGradientOn S (difference e h u) (difference e h W) := by
  have hu := local_difference_memLp hS hK hSK ht hw.1
  have hW := local_difference_memLp hS hK hSK ht hw.2.1
  refine ⟨hu, hW, fun i v hv => ?_⟩
  have hvs := hv.2.2 rfl
  have hvsK : EnergyTest .dirichlet K v := ⟨hv.1, hv.2.1, fun _ => hvs.trans hSK⟩
  let z := h • e
  let vz := fun x => v (x - z)
  have hvzS : tsupport vz ⊆ (fun x => x - z) ⁻¹' S := test_translate_support z hvs
  have hvzK : EnergyTest .dirichlet K vz := by
    have hpre : tsupport vz ⊆ (fun x => x - z) ⁻¹' tsupport v :=
      test_translate_support z Subset.rfl
    refine ⟨hv.1.comp (contDiff_id.sub contDiff_const),
      ?_, fun _ x hx => ?_⟩
    · have hc : Continuous (fun x : Point d => x + z) := continuous_id.add continuous_const
      have hcomp := hv.2.1.image hc
      refine hcomp.of_isClosed_subset (isClosed_tsupport _) fun x hx => ?_
      exact ⟨x - z, hpre hx, sub_add_cancel x z⟩
    · have hx' := hvzS hx
      change x - z ∈ S at hx'
      have hh : x - z + z ∈ K := ht _ hx'
      simpa only [sub_add_cancel] using hh
  have hvLp := hv.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hv.2.1
  have hvdLp : MemLp (derivCoord i v) 2 volume :=
    ((hv.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hv.2.1.of_isClosed_subset (isClosed_tsupport _) (support_deriv_coord v i))
  have hrew : fluxRow (difference e h W) i = difference e h (fluxRow W i) := by
    funext x
    ext α
    rfl
  refine ⟨flat_inner_integrable_two hu (hvdLp.mono_measure Measure.restrict_le_self),
    flat_inner_integrable_two ((rowCLM i).comp_memLp' hW) (hvLp.mono_measure Measure.restrict_le_self), ?_⟩
  rw [hrew, local_difference_pairing hS hK hSK ht hw.1 hvdLp ((support_deriv_coord v i).trans hvs),
    local_difference_pairing hS hK hSK ht
      (show MemLp (fluxRow W i) 2 (volume.restrict K) from (rowCLM i).comp_memLp' hw.2.1) hvLp hvs]
  have h1 := (hw.2.2 i vz hvzK).2.2
  have h2 := (hw.2.2 i v hvsK).2.2
  simp only [vz, z, translate_deriv] at h1
  rw [h1, h2]
  ring

private theorem stack_norm_le (w : Fin d → Value m) :
    ‖vec (fun (i, α) => w i α)‖ ≤ ∑ i, ‖w i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ i, ∑ α, w i α ^ 2) ≤ (∑ i, ‖w i‖) ^ 2
  simp_rw [← EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg (w i)

private theorem stack_memLp {μ : Measure (Point d)} (w : Fin d → Field d m)
    (hw : ∀ i, MemLp (w i) 2 μ) :
    MemLp (fun x => vec (fun (i, α) => w i x α)) 2 μ ∧
      normLp 2 μ (fun x => vec (fun (i, α) => w i x α)) ≤ ∑ i, normLp 2 μ (w i) := by
  have hm : AEMeasurable (fun x (i : Fin d × Fin m) => w i.1 x i.2) μ := by
    apply AEMeasurable.of_eval
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i.2).measurable.comp_aemeasurable
      (hw i.1).aemeasurable
  have he : AEStronglyMeasurable (fun x => vec (fun (i, α) => w i x α)) μ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).measurable.comp_aemeasurable
      hm).aestronglyMeasurable
  let g : Fin d → Point d → ℝ := fun i x => ‖w i x‖
  have hg (i : Fin d) : MemLp (g i) 2 μ := (hw i).norm
  have hs : MemLp (∑ i, g i) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum' Finset.univ (fun i _ => hg i)
  have hbound (x : Point d) : ‖vec (fun (i, α) => w i x α)‖ ≤ (∑ i, g i) x := by
    rw [Finset.sum_apply]
    exact stack_norm_le (fun i => w i x)
  refine ⟨hs.mono' he (.of_forall hbound), ?_⟩
  rw [normLp, show exponent 2 = 2 by norm_num [exponent]]
  refine (lpNorm_mono_real hs hbound).trans ?_
  simpa only [g, lpNorm_norm, (hw _).aestronglyMeasurable, normLp,
    show exponent 2 = 2 by norm_num [exponent]] using
    (lpNorm_sum_le (s := Finset.univ) (fun i _ => hg i) (by norm_num))

private theorem bounded_smul_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Point d)} {u : Point d → E} {a : Point d → ℝ}
    (hu : MemLp u 2 μ) (ha : Continuous a) {C : ℝ} (hb : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x => a x • u x) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => a x • u x) μ :=
    ha.aestronglyMeasurable.smul hu.aestronglyMeasurable
  apply hu.of_le_mul (c := C) hm
  exact .of_forall fun x => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private theorem support_smul_test {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a)
    {K : Set (Point d)} {v : Field d m} (hv : EnergyTest .dirichlet K v) :
    EnergyTest .dirichlet K (fun x => a x • v x) := by
  change EnergyTest .dirichlet K (a • v)
  exact ⟨ha.smul hv.1, HasCompactSupport.smul_left (f := a) hv.2.1,
    fun _ => (tsupport_smul_subset_right a v).trans (hv.2.2 rfl)⟩

private theorem derivCoord_smul {a : Point d → ℝ} {v : Field d m} {x : Point d}
    (ha : DifferentiableAt ℝ a x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    derivCoord i (fun y => a y • v y) x =
      a x • derivCoord i v x + derivCoord i a x • v x := by
  change fderiv ℝ (a • v) x (basis i) = _
  rw [(ha.hasFDerivAt.smul hv.hasFDerivAt).fderiv]
  rfl

private theorem weak_product {K : Set (Point d)} {u : Field d m} {W : FluxField d m}
    (hw : HasWeakGradientOn K u W) {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a)
    {C : ℝ} (ha₀ : ∀ x, ‖a x‖ ≤ C) (ha₁ : ∀ i x, ‖derivCoord i a x‖ ≤ C) :
    HasWeakGradientOn K (fun x => a x • u x)
      (fun x => vec fun (i, α) => (a x • fluxRow W i x + derivCoord i a x • u x) α) := by
  let μ := volume.restrict K
  let Z : Fin d → Field d m := fun i x => a x • fluxRow W i x + derivCoord i a x • u x
  have hua := bounded_smul_memLp hw.1 ha.continuous ha₀
  have hW (i : Fin d) : MemLp (fluxRow W i) 2 μ := (rowCLM i).comp_memLp' hw.2.1
  have hda (i : Fin d) : Continuous (derivCoord i a) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hZ (i : Fin d) : MemLp (Z i) 2 μ :=
    (bounded_smul_memLp (hW i) ha.continuous ha₀).add (bounded_smul_memLp hw.1 (hda i) (ha₁ i))
  refine ⟨hua, (stack_memLp Z hZ).1, fun i v hv => ?_⟩
  have hv2 := hv.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ) hv.2.1
  have hvd : MemLp (derivCoord i v) 2 μ :=
    ((hv.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hv.2.1.of_isClosed_subset (isClosed_tsupport _) (support_deriv_coord v i))
  have hres₁ := flat_inner_integrable_two hua hvd
  have hres₂ := flat_inner_integrable_two (hZ i) hv2
  refine ⟨hres₁, hres₂, ?_⟩
  have htest := (hw.2.2 i _ (support_smul_test ha hv)).2.2
  have hd (x : Point d) :=
    derivCoord_smul (ha.differentiable (by simp) x) (hv.1.differentiable (by simp) x) i
  have hmove (c : ℝ) (v w : Value m) : inner ℝ v (c • w) = inner ℝ (c • v) w := by
    rw [real_inner_smul_left, real_inner_smul_right]
  simp only [hd, inner_add_right, hmove] at htest
  have hI₁ := flat_inner_integrable_two (bounded_smul_memLp hw.1 (hda i) (ha₁ i)) hv2
  rw [integral_add hres₁ hI₁] at htest
  change (∫ x in K, inner ℝ (a x • u x) (derivCoord i v x)) =
    -(∫ x in K, inner ℝ (Z i x) (v x))
  simp only [Z, inner_add_left]
  rw [integral_add (flat_inner_integrable_two (bounded_smul_memLp (hW i) ha.continuous ha₀) hv2) hI₁]
  linarith only [htest]

private theorem adjoint_flat_difference {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : ℕ} (flat : Bool) {a : Fin (q + 1)}
    (ha : FlatShift q flat a) {s R h : ℝ} (hsR : s < R) (hh : |h| < R - s)
    {U V : Point (q + 1) → E}
    (hU : MemLp U 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hV : MemLp V 2 volume) (hVs : tsupport V ⊆ Metric.ball 0 s) :
    (∫ x in flatRegion q flat ∩ Metric.ball 0 s, inner ℝ (difference (basis a) h U x) (V x)) =
      -(∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (U x) (difference (basis a) (-h) V x)) := by
  let e := basis a
  let D := flatRegion q flat
  let K := D ∩ Metric.ball 0 R
  let S := D ∩ Metric.ball 0 s
  let U₀ := K.indicator U
  have hD : MeasurableSet D := by
    cases flat
    · exact measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ (Fin.last q)).measurable
    · simp [D, flatRegion]
  have hK : MeasurableSet K := hD.inter Metric.isOpen_ball.measurableSet
  have hS : MeasurableSet S := hD.inter Metric.isOpen_ball.measurableSet
  have hSK : S ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hsR.le)
  have he : ‖e‖ = 1 := by simp [e, basis]
  have hshift (x : Point (q + 1)) (hx : x ∈ S) : x + h • e ∈ K :=
    ⟨(flat_mem_shift flat a ha h x).2 hx.1, shifted_ball he hx.2 hh⟩
  have heq : (fun x => inner ℝ (difference e h U₀ x) (V x)) =
      S.indicator (fun x => inner ℝ (difference e h U x) (V x)) := by
    funext x
    by_cases hx : x ∈ S
    · simp [difference, U₀, hx, hSK hx, hshift x hx]
    · by_cases hxD : x ∈ D
      · have hvx : V x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx ⟨hxD, hVs h⟩)).eq_of_nhds
        simp [hx, hvx]
      · have hxK : x ∉ K := fun hp => hxD hp.1
        have hxK' : x + h • e ∉ K := fun hp => hxD ((flat_mem_shift flat a ha h x).1 hp.1)
        simp [difference, U₀, hxK, hxK', hx]
  have hU₀ : MemLp U₀ 2 volume := (memLp_indicator_iff_restrict hK).2 hU
  have hpair := pairing_difference hU₀ hV e h
  rw [heq, integral_indicator hS] at hpair
  have hrw (v : Point (q + 1) → E) : (∫ x, inner ℝ (U₀ x) (v x)) =
      ∫ x in K, inner ℝ (U x) (v x) := pairing_indicator_left hK v U
  rw [hrw, hrw] at hpair
  change _ = -(∫ x in K, inner ℝ (U x) (difference e (-h) V x))
  rw [hpair]
  simp only [difference, neg_smul, ← sub_eq_add_neg, inv_neg, inner_neg_right,
    real_inner_smul_right, inner_sub_right, integral_neg, integral_const_mul, neg_neg]
  have hI : Integrable (fun x => inner ℝ (U x) (V (x - h • e))) (volume.restrict K) := by
    simpa only [sub_eq_add_neg] using
      flat_inner_integrable_two hU ((memLp_translate hV (-(h • e))).mono_measure Measure.restrict_le_self)
  rw [integral_sub hI (flat_inner_integrable_two hU (hV.mono_measure Measure.restrict_le_self))]

private theorem difference_grad (e : Point d) (h : ℝ) {v : Field d m} (hv : ContDiff ℝ ∞ v) :
    gradVec (difference e h v) = difference e h (gradVec v) := by
  funext x
  ext ⟨i, α⟩
  change (fderiv ℝ (h⁻¹ • ((fun y => v (y + h • e)) - v)) x (basis i)) α = _
  have hd : DifferentiableAt ℝ (fun y => v (y + h • e)) x :=
    (hv.differentiable (by simp) (x + h • e)).comp x (differentiableAt_id.add_const _)
  rw [fderiv_const_smul (hd.sub (hv.differentiable (by simp) x)),
    fderiv_sub hd (hv.differentiable (by simp) x), fderiv_comp_add_right]
  rfl

private theorem grad_support (v : Field d m) : tsupport (gradVec v) ⊆ tsupport v := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by ext ⟨i, α⟩; simp [gradVec, vec, derivCoord, fderiv_of_notMem_tsupport ℝ hn])

private theorem smooth_grad_memLp {v : Field d m} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : MemLp (gradVec v) 2 volume := by
  have hd (i : Fin d) : ContDiff ℝ 0 (derivCoord i v) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hg : ContDiff ℝ 0 (gradVec v) :=
    contDiff_euclidean.mpr (fun i => (contDiff_euclidean.mp (hd i.1)) i.2)
  exact hg.continuous.memLp_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) (grad_support v))

private theorem smooth_weak {K : Set (Point d)} (hK : MeasurableSet K)
    {v : Field d m} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    HasWeakGradientOn K v (gradVec v) := by
  have hv₂ : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hg₂ := smooth_grad_memLp hv hvc
  let μ := volume.restrict K
  refine ⟨hv₂.mono_measure Measure.restrict_le_self, hg₂.mono_measure Measure.restrict_le_self,
    fun i φ hφ => ?_⟩
  have hφ₂ : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hφd₂ : MemLp (derivCoord i φ) 2 volume := (rowCLM i).comp_memLp'
    (smooth_grad_memLp hφ.1 hφ.2.1)
  have hvd₂ : MemLp (derivCoord i v) 2 volume := (rowCLM i).comp_memLp' hg₂
  have hL := flat_inner_integrable_two hv₂ hφd₂
  have hR := flat_inner_integrable_two hvd₂ hφ₂
  refine ⟨hL.mono_measure Measure.restrict_le_self, hR.mono_measure Measure.restrict_le_self, ?_⟩
  have hgl :
      (∫ x, inner ℝ (v x) (derivCoord i φ x)) = -(∫ x, inner ℝ (derivCoord i v x) (φ x)) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (B := innerSL ℝ) (v := basis i) hR hL (flat_inner_integrable_two hv₂ hφ₂)
      (fun x _ => hv.differentiable (by simp) x) (fun x _ => hφ.1.differentiable (by simp) x)
  have hi (b c : Field d m) (hc : tsupport c ⊆ K) :
      (∫ x, inner ℝ (b x) (c x)) = ∫ x in K, inner ℝ (b x) (c x) := by
    have hpoint : (fun x => inner ℝ (b x) (c x)) =
        K.indicator (fun x => inner ℝ (b x) (c x)) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · have hc0 : c x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp (fun hy => hx (hc hy))).eq_of_nhds
        simp [hx, hc0]
    exact congrArg (fun f : Point d → ℝ => ∫ x, f x) hpoint |>.trans (integral_indicator hK)
  rw [hi v _ ((support_deriv_coord φ i).trans (hφ.2.2 rfl)), hi _ φ (hφ.2.2 rfl)] at hgl
  exact hgl

private theorem test_difference {K : Set (Point d)} {bc : BoundaryCondition}
    {v : Field d m} (hv : EnergyTest bc K v) (e : Point d) (h : ℝ)
    (hK : ∀ x, x + h • e ∈ K ↔ x ∈ K) :
    EnergyTest bc K (difference e h v) := by
  let z := h • e
  let v' := fun x => v (x + z)
  have hc : Continuous (fun x : Point d => x - z) := continuous_id.sub continuous_const
  have hvs : tsupport v' ⊆ (fun x => x + z) ⁻¹' tsupport v := by
    simpa [v'] using test_translate_support (-z) (U := tsupport v) (v := v) Subset.rfl
  have hcomp : HasCompactSupport v' :=
    (hv.2.1.image hc).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
      ⟨x + z, hvs hx, add_sub_cancel_right x z⟩
  have hsub : tsupport (difference e h v) ⊆ tsupport v' ∪ tsupport v := by
    exact (tsupport_smul_subset_right (fun _ : Point d => h⁻¹) (v' - v)).trans (tsupport_sub v' v)
  have hcmp : HasCompactSupport (difference e h v) :=
    HasCompactSupport.smul_left (f := (fun _ : Point d => h⁻¹)) (hcomp.sub hv.2.1)
  refine ⟨?_, hcmp, fun hbc x hx => ?_⟩
  · exact ((hv.1.comp (contDiff_id.add contDiff_const)).sub hv.1).const_smul _
  · rcases hsub hx with hx' | hx'
    · exact (hK x).1 (hv.2.2 hbc (hvs hx'))
    · exact hv.2.2 hbc hx'

private theorem normLp_row_le {μ : Measure (Point d)} {W : FluxField d m}
    (hW : MemLp W 2 μ) (i : Fin d) : normLp 2 μ (fluxRow W i) ≤ normLp 2 μ W := by
  have hWi : MemLp (fluxRow W i) 2 μ := (rowCLM i).comp_memLp' hW
  simp only [normLp, ← toReal_eLpNorm, show exponent 2 = 2 by norm_num [exponent]]
  exact ENNReal.toReal_mono hW.eLpNorm_ne_top
    (eLpNorm_mono_ae hWi.aestronglyMeasurable (Eventually.of_forall fun x => row_norm_le i (W x)))

end BoundaryLayers
