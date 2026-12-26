/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Whole-space averaging estimates for the smoothing argument of SLN L2126–2131
and L2162–2179. -/

open MeasureTheory Measure Set Metric Function ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

noncomputable section

namespace BoundaryLayers.BdrySmoothing

private theorem eLpNorm_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa only [ENNReal.rpow_two, NNReal.coe_ofNat, ENNReal.coe_ofNat] using
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

/-- Averaging over a probability space preserves a uniform bound on section norms. -/
public theorem average_L2 {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {g : X × Y → F} (hg : AEStronglyMeasurable g (μ.prod ν))
    {B : ℝ≥0∞} (hB : B ≠ (∞ : ℝ≥0∞))
    (hs : ∀ᵐ y ∂ν, eLpNorm (fun x => g (x, y)) 2 μ ≤ B) :
    MemLp (fun x => ∫ y, g (x, y) ∂ν) 2 μ ∧
      eLpNorm (fun x => ∫ y, g (x, y) ∂ν) 2 μ ≤ B := by
  let q : X × Y → ℝ≥0∞ := fun xy => ‖g xy‖ₑ ^ 2
  have hq : AEMeasurable q (μ.prod ν) := hg.enorm.pow_const 2
  have hqB : (∫⁻ xy, q xy ∂μ.prod ν) ≤ B ^ 2 := by
    rw [lintegral_prod_symm _ hq]
    conv_rhs => rw [show B ^ 2 = ∫⁻ _ : Y, B ^ 2 ∂ν by simp]
    apply lintegral_mono_ae
    filter_upwards [hs, hg.prodMk_right] with y hy hym
    rw [show (∫⁻ x, q (x, y) ∂μ) = eLpNorm (fun x => g (x, y)) 2 μ ^ 2 from
      (eLpNorm_sq hym).symm]
    exact pow_le_pow_left' hy 2
  have hgm : MemLp g 2 (μ.prod ν) := by
    have hlt := hqB.trans_lt (ENNReal.pow_lt_top hB.lt_top)
    rw [show (∫⁻ xy, q xy ∂μ.prod ν) = eLpNorm g 2 (μ.prod ν) ^ 2 from
      (eLpNorm_sq hg).symm] at hlt
    change eLpNorm g 2 (μ.prod ν) < (∞ : ℝ≥0∞)
    by_contra! he
    simp [top_unique he] at hlt
  have hsq := (memLp_two_iff_integrable_sq_norm hg).1 hgm
  have hj : ∀ᵐ x ∂μ, ‖∫ y, g (x, y) ∂ν‖ₑ ^ 2 ≤ ∫⁻ y, q (x, y) ∂ν := by
    filter_upwards [hg.prodMk_left, hsq.prod_right_ae] with x hxm hxi
    have hgi := ((memLp_two_iff_integrable_sq_norm hxm).2 hxi).integrable (by norm_num)
    have hc : ConvexOn ℝ univ (fun z : F => ‖z‖ ^ 2) :=
      convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
    have hb := hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hgi hxi
    have he := ENNReal.ofReal_le_ofReal hb
    rw [ofReal_integral_eq_lintegral_ofReal hxi (ae_of_all _ fun _ => sq_nonneg _)] at he
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using he
  have hm := hg.integral_prod_right'
  have hn : eLpNorm (fun x => ∫ y, g (x, y) ∂ν) 2 μ ≤ B := by
    have hpow : eLpNorm (fun x => ∫ y, g (x, y) ∂ν) 2 μ ^ 2 ≤ B ^ 2 := by
      rw [eLpNorm_sq hm]
      exact (lintegral_mono_ae hj).trans ((lintegral_prod _ hq).symm.trans_le hqB)
    simpa only [ENNReal.rpow_two] using
      (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp (by
        simpa only [ENNReal.rpow_two] using hpow)
  exact ⟨hn.trans_lt hB.lt_top, hn⟩

variable {d : ℕ}

/-- The fixed shape of the dilation, with inner radius one half the outer radius. -/
@[expose] public def bump (d : ℕ) (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : Point d) :=
  ⟨a / 2, a, by positivity, by linarith⟩

theorem bump_apply {a : ℝ} (ha : 0 < a) (x : Point d) :
    bump d a ha x = bump d 1 one_pos (a⁻¹ • x) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  simp only [bump, sub_zero, smul_smul]
  have hr : a / (a / 2) = (1 : ℝ) / (1 / 2) := by field_simp
  have hs : (a / 2)⁻¹ = ((1 : ℝ) / 2)⁻¹ * a⁻¹ := by field_simp
  rw [hr, hs]

public theorem mollifier_eq_bump {a : ℝ} (ha : 0 < a) :
    bdryMollifier d a = (bump d a ha).normed volume := by
  have hi : (∫ x, bump d a ha x) = a ^ d * ∫ x, bump d 1 one_pos x := by
    simp_rw [bump_apply ha]
    rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := inv_nonneg.mpr ha.le)]
    simp [finrank_euclideanSpace, smul_eq_mul, inv_pow]
  funext x
  rw [ContDiffBump.normed_def, hi, bump_apply ha]
  change a⁻¹ ^ d * ((bump d 1 one_pos) (a⁻¹ • x) / ∫ y, bump d 1 one_pos y) = _
  rw [inv_pow]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Bump convolution for a field with any complete normed target. -/
@[expose] public def convolve (b : ContDiffBump (0 : Point d)) (f : Point d → F) : Point d → F :=
  f ⋆[(lsmul ℝ ℝ (E := F)).flip, volume] b.normed volume

omit [CompleteSpace F] in
public theorem convolve_smooth (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    (hf : MemLp f 2 volume) : ContDiff ℝ ∞ (convolve b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_right _
    (hf.locallyIntegrable (by norm_num)) b.contDiff_normed

omit [CompleteSpace F] in
public theorem convolve_integrable (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    (hf : MemLp f 2 volume) (x : Point d) :
    Integrable (fun y => b.normed volume (x - y) • f y) :=
  b.hasCompactSupport_normed.convolutionExists_right (lsmul ℝ ℝ (E := F)).flip
    (hf.locallyIntegrable (by norm_num)) b.continuous_normed x

private def bumpMeasure (b : ContDiffBump (0 : Point d)) : Measure (Point d) :=
  volume.withDensity fun y => ENNReal.ofReal (b.normed volume y)

private instance (b : ContDiffBump (0 : Point d)) : IsProbabilityMeasure (bumpMeasure b) := by
  constructor
  rw [bumpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed
      (ae_of_all _ b.nonneg_normed), b.integral_normed]
  simp

private theorem ae_bumpMeasure (b : ContDiffBump (0 : Point d)) :
    ∀ᵐ y ∂bumpMeasure b, y ∈ ball 0 b.rOut := by
  rw [ae_iff, bumpMeasure]
  change (volume.withDensity _) (ball (0 : Point d) b.rOut)ᶜ = 0
  rw [withDensity_apply _ isOpen_ball.measurableSet.compl]
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
  rw [← b.support_normed_eq (μ := volume)] at hy
  simp [notMem_support.mp hy]

omit [CompleteSpace F] in
private theorem convolve_eq_average (b : ContDiffBump (0 : Point d)) (f : Point d → F)
    (x : Point d) : convolve b f x = ∫ y, f (x - y) ∂bumpMeasure b := by
  unfold bumpMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (b.continuous_normed.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (b.nonneg_normed _)]
  change (∫ y, b.normed volume (x - y) • f y) = _
  rw [← integral_sub_left_eq_self
    (fun y => b.normed volume y • f (x - y)) volume x]
  simp

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem joint_sub (ν : Measure (Point d)) [SFinite ν] {f : Point d → F}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun xy : Point d × Point d => f (xy.1 - xy.2))
      ((volume : Measure (Point d)).prod ν) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_fst.comp
    (measurePreserving_sub_prod volume ν).quasiMeasurePreserving)

omit [NormedSpace ℝ F] [CompleteSpace F] in
public theorem eLpNorm_translate (f : Point d → F) (hf : MemLp f 2 volume) (y : Point d) :
    eLpNorm (fun x => f (x - y)) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_sub_right volume y)

public theorem convolve_bound (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    (hf : MemLp f 2 volume) :
    MemLp (convolve b f) 2 volume ∧ eLpNorm (convolve b f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [funext (convolve_eq_average b f)]
  exact average_L2 (joint_sub (bumpMeasure b) hf.aestronglyMeasurable) hf.eLpNorm_lt_top.ne
    (ae_of_all _ fun y => (eLpNorm_translate f hf y).le)

public theorem convolve_error_bound (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    (hf : MemLp f 2 volume) {B : ℝ≥0∞} (hB : B ≠ (∞ : ℝ≥0∞))
    (ht : ∀ y ∈ ball (0 : Point d) b.rOut,
      eLpNorm (fun x => f (x - y) - f x) 2 volume ≤ B) :
    eLpNorm (convolve b f - f) 2 volume ≤ B := by
  have he (x : Point d) : (convolve b f - f) x =
      ∫ y, f (x - y) - f x ∂bumpMeasure b := by
    have hi := (convolve_integrable b hf x).comp_sub_left x
    have hm : Measurable (fun y => ENNReal.ofReal (b.normed volume y)) :=
      b.continuous_normed.measurable.ennreal_ofReal
    have hi' : Integrable (fun y => f (x - y)) (bumpMeasure b) := by
      rw [bumpMeasure, integrable_withDensity_iff_integrable_smul' hm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simpa only [sub_sub_cancel, ENNReal.toReal_ofReal (b.nonneg_normed _)] using hi
    rw [Pi.sub_apply, convolve_eq_average, integral_sub hi' (integrable_const _), integral_const]
    simp
  rw [funext he]
  exact (average_L2 ((joint_sub (bumpMeasure b) hf.aestronglyMeasurable).sub
    hf.aestronglyMeasurable.comp_fst) hB ((ae_bumpMeasure b).mono ht)).2

omit [CompleteSpace F] in
/-- Translations converge to the original field in the whole-space (L^2) norm. -/
public theorem translation_small {f : Point d → F} (hf : MemLp f 2 volume)
    {e : ℝ} (he : 0 < e) :
    ∃ r > 0, ∀ y ∈ ball (0 : Point d) r,
      eLpNorm (fun x => f (x - y) - f x) 2 volume ≤ ENNReal.ofReal e := by
  let t := e / 3
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨g, hgc, hfg, hg, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr ht)
  obtain ⟨R, hR⟩ := hgc.isBounded.subset_ball (0 : Point d)
  let S := closedBall (0 : Point d) (R + 1)
  let K := (volume S) ^ (1 / (2 : ℝ≥0∞).toReal)
  have hK : K ≠ (∞ : ℝ≥0∞) := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact (isCompact_closedBall (0 : Point d) (R + 1)).measure_lt_top (μ := volume) |>.ne
  let c := t / (K.toReal + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) c hc
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro y hy
  have hy' := mem_ball_zero_iff.mp hy
  let T := fun x : Point d => x - y
  have hT := measurePreserving_sub_right (volume : Measure (Point d)) y
  have hfs : MemLp (f ∘ T) 2 volume := hf.comp_measurePreserving hT
  have hgs : MemLp (g ∘ T) 2 volume := hgm.comp_measurePreserving hT
  have hgsup : support (g ∘ T) ⊆ S := by
    intro x hx
    have hx' := mem_ball_zero_iff.mp (hR (subset_tsupport _ hx))
    apply mem_closedBall_zero_iff.mpr
    have hnorm := norm_add_le (x - y) y
    rw [sub_add_cancel] at hnorm
    linarith [(lt_min_iff.mp hy').2]
  have hgsup' : support g ⊆ S := fun x hx =>
    mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hR (subset_tsupport _ hx))])
  have hgg := eLpNorm_sub_le_of_dist_bdd volume (p := 2) (by norm_num)
    isClosed_closedBall.measurableSet.nullMeasurableSet hc.le
    (hgs.sub hgm).aestronglyMeasurable
    (fun x => (huc (show dist (T x) x < r by
      simpa [T, dist_eq_norm] using (lt_min_iff.mp hy').1)).le) hgsup hgsup'
  have hct : ENNReal.ofReal c * K ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have htfg : eLpNorm (f ∘ T - g ∘ T) 2 volume ≤ ENNReal.ofReal t :=
    (eLpNorm_translate (f - g) (hf.sub hgm) y).le.trans hfg
  have hgf : eLpNorm (g - f) 2 volume ≤ ENNReal.ofReal t := by
    rw [← neg_sub, eLpNorm_neg]
    exact hfg
  change eLpNorm (f ∘ T - f) 2 volume ≤ _
  have hsum : f ∘ T - f = (f ∘ T - g ∘ T) + (g ∘ T - g) + (g - f) := by abel
  rw [hsum]
  calc
    _ ≤ eLpNorm ((f ∘ T - g ∘ T) + (g ∘ T - g)) 2 volume + eLpNorm (g - f) 2 volume :=
      eLpNorm_add_le (by norm_num)
    _ ≤ (ENNReal.ofReal t + ENNReal.ofReal t) + ENNReal.ofReal t :=
      add_le_add ((eLpNorm_add_le (by norm_num)
        ).trans
          (add_le_add htfg (hgg.trans hct))) hgf
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add ht.le ht.le, ← ENNReal.ofReal_add (by positivity) ht.le]
      congr 1
      dsimp [t]
      ring

end BoundaryLayers.BdrySmoothing
