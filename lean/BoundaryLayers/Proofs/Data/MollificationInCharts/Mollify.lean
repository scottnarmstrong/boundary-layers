/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Local smoothing for the two-point estimate. SZ17 L1156–1183, with the
two-sided weight of PROOF §7.6. -/

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

private theorem mollify_derivative_bound {n : ℕ} {ι : Type} [Fintype ι]
    {k : Point n → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hmass : ∫ z, k z = 1) {g : Point n → Vec ι} (hg : LocallyIntegrable g volume)
    (x : Point n) (a : Vec ι) {bound : Point n → ℝ} (hb : Integrable bound)
    (hbound : ∀ᵐ z ∂volume,
      ‖fderiv ℝ k z‖ * ‖g (x - z) - a‖ ≤ bound z) :
    ‖fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] g) x‖ ≤ ∫ z, bound z := by
  let g₀ : Point n → Vec ι := fun y => g y - a
  have hg₀ : LocallyIntegrable g₀ volume := hg.sub (locallyIntegrable_const a)
  have heq : (k ⋆[lsmul ℝ ℝ, volume] g₀) =
      fun y => (k ⋆[lsmul ℝ ℝ, volume] g) y - a := by
    funext y
    have hi := hkc.convolutionExists_left (lsmul ℝ ℝ) hk.continuous hg y
    change Integrable (fun z => k z • g (y - z)) at hi
    simp only [convolution_def, lsmul_apply, g₀, smul_sub]
    rw [integral_sub hi ((hk.continuous.integrable_of_hasCompactSupport hkc).smul_const a),
      integral_smul_const, hmass, one_smul]
  have hd := (hkc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hk.of_le (by simp)) hg₀ x)
  have hd' := (hkc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hk.of_le (by simp)) hg x).sub_const a
  have hder := hkc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hk.of_le (by simp)) hg x
  rw [← heq] at hd'
  rw [hder.fderiv, hd'.unique hd]
  change ‖∫ z, (lsmul ℝ ℝ : ℝ →L[ℝ] Vec ι →L[ℝ] Vec ι).precompL (Point n)
    (fderiv ℝ k z) (g₀ (x - z))‖ ≤ ∫ z, bound z
  refine norm_integral_le_of_norm_le hb (hbound.mono fun z hz => ?_)
  refine le_trans ?_ hz
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun y => ?_
  simp only [precompL_apply, lsmul_apply, norm_smul, Real.norm_eq_abs]
  have h := (fderiv ℝ k z).le_opNorm y
  rw [Real.norm_eq_abs] at h
  dsimp only [g₀]
  calc
    |fderiv ℝ k z y| * ‖g (x - z) - a‖ ≤
        (‖fderiv ℝ k z‖ * ‖y‖) * ‖g (x - z) - a‖ := by gcongr
    _ = _ := by ring

private theorem integrable_kernel_mul {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : Point n → ℝ} (hk : Measurable k) (hn : ∀ z, 0 ≤ k z)
    {K : ℝ} (hK : ∀ z, k z ≤ K) {g : Point n → F} (hg : Integrable g)
    (x : Point n) : Integrable (fun z => k z • g (x - z)) := by
  have hi := hg.comp_sub_left x
  apply (hi.norm.const_mul K).mono' (hk.aestronglyMeasurable.smul hi.aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change ‖k z • g (x - z)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn z)]
    exact mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _)

/-- Averaging with a bounded probability density is contractive on finite Lᵖ. -/
private theorem mollify_contraction {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {k : Point n → ℝ}
    (hk : Measurable k) (hki : Integrable k) (hn : ∀ z, 0 ≤ k z)
    {K : ℝ} (hK : ∀ z, k z ≤ K) (hmass : ∫ z, k z = 1)
    {p : ℝ} (hp : 1 ≤ p) {g : Point n → F}
    (hg : Integrable g) (hgp : MemLp g (exponent p)) :
    LpBound p volume (k ⋆[lsmul ℝ ℝ, volume] g) (normLp p volume g) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have h₀ : exponent p ≠ 0 := by simp [exponent, hp']
  have hfinite : exponent p ≠ (⊤ : ℝ≥0∞) := by simp [exponent]
  have he : (exponent p).toReal = p := ENNReal.toReal_ofReal hp'.le
  have hgp' : Integrable (fun y => ‖g y‖ ^ p) := by
    simpa only [he] using hgp.integrable_norm_rpow h₀ hfinite
  let kp : Point n → ℝ≥0 := fun z => Real.toNNReal (k z)
  have hkm : Measurable kp := hk.real_toNNReal
  have hcoe : ∀ z, (kp z : ℝ) = k z := fun z => Real.coe_toNNReal _ (hn z)
  let μ := (volume : Measure (Point n)).withDensity (fun z => (kp z : ℝ≥0∞))
  let : IsProbabilityMeasure μ := ⟨by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral]
    · simp only [hcoe, hmass, ENNReal.ofReal_one]
    · simpa only [hcoe] using hki⟩
  let v := k ⋆[lsmul ℝ ℝ, volume] g
  let G := k ⋆[lsmul ℝ ℝ, volume] (fun y => ‖g y‖ ^ p)
  have hvm : AEStronglyMeasurable v volume :=
    hki.aestronglyMeasurable.convolution _ hg.aestronglyMeasurable
  have hGi : Integrable G := hki.integrable_convolution _ hgp'
  have hle (x : Point n) : ‖v x‖ ^ p ≤ G x := by
    have hi : Integrable (fun z => g (x - z)) μ :=
      (integrable_withDensity_iff_integrable_smul hkm).2 (by
        simpa only [NNReal.smul_def, hcoe] using integrable_kernel_mul hk hn hK hg x)
    have hi' : Integrable (fun z => ‖g (x - z)‖ ^ p) μ :=
      (integrable_withDensity_iff_integrable_smul hkm).2 (by
        simpa only [NNReal.smul_def, hcoe] using integrable_kernel_mul hk hn hK hgp' x)
    have hJ := (convexOn_rpow hp).map_integral_le
      (Real.continuous_rpow_const hp'.le).continuousOn isClosed_Ici
      (Eventually.of_forall fun z => show ‖g (x - z)‖ ∈ Ici 0 from norm_nonneg _) hi.norm hi'
    calc
      ‖v x‖ ^ p ≤ (∫ z, ‖g (x - z)‖ ∂μ) ^ p := by
        apply Real.rpow_le_rpow (norm_nonneg _) _ hp'.le
        have h := norm_integral_le_integral_norm (μ := μ) (fun z => g (x - z))
        rwa [integral_withDensity_eq_integral_smul hkm, show
          (fun z => kp z • g (x - z)) = (fun z => k z • g (x - z)) by
            funext z
            rw [NNReal.smul_def, hcoe]] at h
      _ ≤ ∫ z, ‖g (x - z)‖ ^ p ∂μ := hJ
      _ = G x := by
        rw [integral_withDensity_eq_integral_smul hkm]
        simp only [G, convolution_def, lsmul_apply, NNReal.smul_def, hcoe]
  have hvp : MemLp v (exponent p) := by
    rw [← integrable_norm_rpow_iff hvm h₀ hfinite, he]
    refine hGi.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_rpow_const hp'.le).comp_aestronglyMeasurable hvm.norm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hle x
  refine ⟨hvp, ?_⟩
  change lpNorm v (exponent p) volume ≤ lpNorm g (exponent p) volume
  simp only [lpNorm_eq_integral_norm_rpow_toReal h₀ hfinite hvm,
    lpNorm_eq_integral_norm_rpow_toReal h₀ hfinite hg.aestronglyMeasurable, he]
  apply Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
    (inv_nonneg.mpr hp'.le)
  calc
    (∫ x, ‖v x‖ ^ p) ≤ ∫ x, G x :=
      integral_mono (by simpa only [he] using hvp.integrable_norm_rpow h₀ hfinite) hGi hle
    _ = ∫ x, ‖g x‖ ^ p := by
      rw [show G = _ from rfl, integral_convolution _ hki hgp', hmass, lsmul_apply, one_smul]

private def localBump (n : ℕ) (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Point n) :=
  ⟨r, 2 * r, hr, by linarith⟩

private def ballDensity (n : ℕ) (s : ℝ) : Point n → ℝ :=
  (Metric.closedBall 0 s).indicator (fun _ => ((volume : Measure (Point n)).real
    (Metric.closedBall 0 s))⁻¹)

private theorem ballDensity_properties (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Measurable (ballDensity n s) ∧ Integrable (ballDensity n s) ∧
      (∀ z, 0 ≤ ballDensity n s z) ∧
      (∀ z, ballDensity n s z ≤ ((volume : Measure (Point n)).real
        (Metric.closedBall 0 s))⁻¹) ∧ ∫ z, ballDensity n s z = 1 := by
  have hpos : 0 < (volume : Measure (Point n)).real (Metric.closedBall 0 s) :=
    ENNReal.toReal_pos ((Metric.measure_ball_pos (volume : Measure (Point n)) 0 hs).trans_le (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  refine ⟨measurable_const.indicator Metric.isClosed_closedBall.measurableSet, ?_, ?_, ?_, ?_⟩
  · rw [ballDensity, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact integrableOn_const (measure_closedBall_lt_top.ne)
  · intro z
    exact indicator_nonneg (fun _ _ => inv_nonneg.mpr hpos.le) _
  · intro z
    exact indicator_le_self' (fun _ _ => inv_nonneg.mpr hpos.le) _
  · rw [ballDensity, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
      smul_eq_mul, mul_inv_cancel₀ hpos.ne']

private theorem localBump_derivative (n : ℕ) :
    ∃ D > 0, ∀ r (hr : 0 < r) z,
      (2 * r) * ‖fderiv ℝ ((localBump n r hr).normed volume) z‖ ≤
        D * ballDensity n (2 * r) z := by
  let b : ContDiffBump (0 : Point n) := localBump n 1 zero_lt_one
  have hc := b.hasCompactSupport_normed (μ := (volume : Measure (Point n)))
  have hs : ContDiff ℝ ∞ (b.normed volume) := b.contDiff_normed
  obtain ⟨K, hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  let A := (volume : Measure (Point n)).real (Metric.closedBall 0 1)
  have hA : 0 < A :=
    ENNReal.toReal_pos ((Metric.measure_ball_pos (volume : Measure (Point n)) 0 zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  let N := Module.finrank ℝ (Point n)
  have hD : 0 < 2 * (1 + max K 0) * (2 ^ N * A) := by positivity
  refine ⟨2 * (1 + max K 0) * (2 ^ N * A), hD, fun r hr z => ?_⟩
  let br := localBump n r hr
  change (2 * r) * ‖fderiv ℝ (br.normed volume) z‖ ≤ _
  have hraw : (br : Point n → ℝ) = fun y => b (r⁻¹ • y) := by
    funext y
    simp [ContDiffBump.apply, br, b, localBump, hr.ne']
  have hscale : br.normed volume = fun y => (r ^ N)⁻¹ • b.normed volume (r⁻¹ • y) := by
    funext y
    simp only [ContDiffBump.normed_def, hraw, Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le,
      smul_eq_mul, N]
    ring
  by_cases hz : z ∈ Metric.closedBall (0 : Point n) (2 * r)
  · have hs' := ((hs.differentiable (by simp)).differentiableAt (x := r⁻¹ • z)).hasFDerivAt
    let L : Point n →L[ℝ] Point n := r⁻¹ • ContinuousLinearMap.id ℝ (Point n)
    have hL : ‖L‖ ≤ r⁻¹ := by
      simp only [L, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
      simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
        (E := Point n)) (inv_nonneg.mpr hr.le)
    have hd := ((hs'.comp z L.hasFDerivAt).const_smul ((r ^ N)⁻¹)).fderiv
    rw [hscale]
    change (2 * r) * ‖fderiv ℝ (fun y => (r ^ N)⁻¹ • b.normed volume (L y)) z‖ ≤ _
    change fderiv ℝ (fun y => (r ^ N)⁻¹ • b.normed volume (L y)) z = _ at hd
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ballDensity, indicator_of_mem hz, Measure.addHaar_real_closedBall' _ _ (by positivity)]
    change (2 * r) * ((r ^ N)⁻¹ * ‖(fderiv ℝ (b.normed volume) (L z)).comp L‖) ≤
      2 * (1 + max K 0) * (2 ^ N * A) * (((2 * r) ^ N) * A)⁻¹
    calc
      _ ≤ (2 * r) * ((r ^ N)⁻¹ * ((1 + max K 0) * r⁻¹)) := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ((hK (L z)).trans
            ((le_max_left K 0).trans (by linarith))) hL (norm_nonneg _) (by positivity))
      _ = _ := by rw [mul_pow]; field_simp
  · have hd : fderiv ℝ (br.normed volume) z = 0 := fderiv_of_notMem_tsupport ℝ (by
      rw [br.tsupport_normed_eq]
      exact hz)
    rw [hd, norm_zero, mul_zero, ballDensity, indicator_of_notMem hz, mul_zero]

private theorem mollify_ae_limit {n : ℕ} {ι : Type} [Fintype ι] {ν : Measure (Point n)}
    [IsFiniteMeasure ν] {v : ℕ → Point n → Vec ι} {u : Point n → Vec ι}
    {M : ℝ} (hu : MemLp u ⊤ ν) (hv : ∀ j, Continuous (v j))
    (hbv : ∀ j x, ‖v j x‖ ≤ M) (hbu : ∀ᵐ x ∂ν, ‖u x‖ ≤ M)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun j => v j x) atTop (𝓝 (u x))) :
    (∀ j, MemLp (v j - u) 2 ν) ∧ Tendsto (fun j => normLp 2 ν (v j - u)) atTop (𝓝 0) := by
  have hm (j : ℕ) : MemLp (v j - u) 2 ν :=
    (MemLp.of_bound (hv j).aestronglyMeasurable M (.of_forall (hbv j))).sub
      (hu.mono_exponent le_top)
  refine ⟨hm, ?_⟩
  have hi : Tendsto (fun j => ∫ x, ‖v j x - u x‖ ^ (2 : ℕ) ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := ν) (f := fun _ => (0 : ℝ))
        (F := fun j x => ‖v j x - u x‖ ^ (2 : ℕ)) (fun _ => (2 * M) ^ (2 : ℕ))
        (fun j => (continuous_pow 2).comp_aestronglyMeasurable (hm j).aestronglyMeasurable.norm)
        (integrable_const _) (fun j => hbu.mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hbv j x])) _)
        (ht.mono fun x hx => by
          simpa using ((hx.sub (tendsto_const_nhds (x := u x))).norm.pow 2)))
  have hp : (exponent 2).toReal = 2 := by norm_num [exponent]
  have hnorm (j : ℕ) :
      normLp 2 ν (v j - u) = (∫ x, ‖v j x - u x‖ ^ (2 : ℕ) ∂ν) ^ ((2 : ℝ)⁻¹) := by
    rw [normLp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num [exponent]) (by simp [exponent])
      (hm j).aestronglyMeasurable, hp]
    norm_num [Real.rpow_natCast]
  simp only [hnorm]
  simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using
    ((Real.continuous_rpow_const (show 0 ≤ (2 : ℝ)⁻¹ by positivity)).tendsto 0).comp hi

/-- SZ17 L1156–1183. Subtract the value at the base point and use the ball
average of the second endpoint's weight. -/
public theorem DataLocalMollify.proof : DataLocalMollify.Stmt := by
  intro n p R hp hR
  obtain ⟨D, hD, hder⟩ := localBump_derivative n
  refine ⟨2 * D, by positivity, ?_⟩
  intro ι _ u w S B _ μ ν hu hw hS hpair
  let U := Metric.ball (0 : Point n) (2 * R)
  let V := Metric.ball (0 : Point n) R
  let g := U.indicator u
  let W := fun x => ‖U.indicator w x‖
  have hmU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hmV : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hνμ : ν ≤ μ := Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl
  have : IsFiniteMeasure μ := ⟨by
    change volume.restrict U univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_ball_lt_top⟩
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hνμ
  have hgt : MemLp g ⊤ volume := (memLp_indicator_iff_restrict hmU).2 hu
  have hgp : MemLp g (exponent p) :=
    (memLp_indicator_iff_restrict hmU).2 (hu.mono_exponent le_top)
  have hgi : Integrable g := (integrable_indicator_iff hmU).2 (hu.integrable le_top)
  have hWi : Integrable W := ((integrable_indicator_iff hmU).2
    (hw.1.integrable (by simpa [exponent] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)))).norm
  have hW : MemLp W (exponent p) :=
    ((memLp_indicator_iff_restrict hmU).2 hw.1).norm
  have hWnorm : normLp p volume W ≤ B := by
    rw [normLp, lpNorm_norm ((memLp_indicator_iff_restrict hmU).2 hw.1).aestronglyMeasurable,
      ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hmU, toReal_eLpNorm]
    exact hw.2
  have hgNorm : normLp p volume g = normLp p μ u := by
    simp only [normLp, ← toReal_eLpNorm, g, eLpNorm_indicator_eq_eLpNorm_restrict hmU]
    rfl
  let r (j : ℕ) := (R / 4) / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hsmall (j : ℕ) : 2 * r j ≤ R := by
    dsimp [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
    nlinarith [mul_nonneg hR.le (Nat.cast_nonneg (α := ℝ) j)]
  let b j := localBump n (r j) (hr j)
  let k j := (b j).normed (volume : Measure (Point n))
  let v j := k j ⋆[lsmul ℝ ℝ, volume] g
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) :=
    (b j).hasCompactSupport_normed.contDiff_convolution_left _ (b j).contDiff_normed
      hgi.locallyIntegrable
  have hp₁ : 1 ≤ p := by linarith
  have hp₁' : 1 ≤ exponent p := by simpa [exponent] using ENNReal.ofReal_le_ofReal hp₁
  have hmass (j : ℕ) : ∫ z, k j z = 1 := (b j).integral_normed
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro j
    let a := ballDensity n (2 * r j)
    obtain ⟨ham, hai, han, haK, ha1⟩ := ballDensity_properties n (mul_pos two_pos (hr j))
    let avg := a ⋆[lsmul ℝ ℝ, volume] W
    have havg := mollify_contraction ham hai han haK ha1 hp₁ hWi hW
    let rhs : Point n → ℝ := D • (W + avg)
    have hRhs : MemLp rhs (exponent p) volume := (hW.add havg.1).const_smul D
    have hbound : ∀ᵐ x ∂ν, ‖fderiv ℝ (v j) x‖ ≤ rhs x := by
      filter_upwards [ae_restrict_mem hmV, ae_mono hνμ hS] with x hx hxS
      have hxU : x ∈ U := Metric.ball_subset_ball (by linarith) hx
      have hi : Integrable (fun z => a z • W (x - z)) := integrable_kernel_mul ham han haK hWi x
      change Integrable (fun z => a z * W (x - z)) at hi
      have hi' : Integrable (fun z => D * (a z * W x + a z * W (x - z))) :=
        ((hai.mul_const (W x)).add hi).const_mul D
      have hgood := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
        (ae_imp_of_ae_restrict hS)
      have hpt : ∀ z ∈ Metric.closedBall (0 : Point n) (2 * r j), x - z ∈ U := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact Metric.mem_ball.mpr (by
          rw [dist_zero_right]
          exact (norm_sub_le _ _).trans_lt (by linarith [hsmall j]))
      have hdx := mollify_derivative_bound (b j).contDiff_normed (b j).hasCompactSupport_normed
        (hmass j) hgi.locallyIntegrable x (u x) hi' (hgood.mono fun z hz => ?_)
      · calc
          _ ≤ ∫ z, D * (a z * W x + a z * W (x - z)) := hdx
          _ = rhs x := by
            change (∫ z, a z) = 1 at ha1
            have haix : Integrable (fun z => a z * W x) := hai.mul_const _
            rw [integral_const_mul, integral_add haix hi, integral_mul_const, ha1,
              one_mul]
            rfl
      · by_cases hz' : z ∈ Metric.closedBall (0 : Point n) (2 * r j)
        · have hy := hpt z hz'
          have hpairs := hpair (x - z) (hz hy) x hxS
          have hdist : dist (x - z) x = ‖z‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          change ‖fderiv ℝ (k j) z‖ * ‖g (x - z) - u x‖ ≤ _
          rw [hdist] at hpairs
          dsimp only [g]
          rw [indicator_of_mem hy]
          rw [Metric.mem_closedBall, dist_zero_right] at hz'
          have hww : w (x - z) + w x ≤ W x + W (x - z) := by
            simp only [W, indicator_of_mem hy, indicator_of_mem hxU, Real.norm_eq_abs]
            linarith [le_abs_self (w (x - z)), le_abs_self (w x)]
          calc
            _ ≤ ‖fderiv ℝ (k j) z‖ * (‖z‖ * (W x + W (x - z))) :=
              mul_le_mul_of_nonneg_left (hpairs.trans
                (mul_le_mul_of_nonneg_left hww (norm_nonneg _))) (norm_nonneg _)
            _ ≤ ‖fderiv ℝ (k j) z‖ * ((2 * r j) * (W x + W (x - z))) := by gcongr
            _ = ((2 * r j) * ‖fderiv ℝ (k j) z‖) * (W x + W (x - z)) := by ring
            _ ≤ (D * a z) * (W x + W (x - z)) :=
              mul_le_mul_of_nonneg_right (hder (r j) (hr j) z) (by positivity)
            _ = _ := by ring
        · have hd : fderiv ℝ (k j) z = 0 := fderiv_of_notMem_tsupport ℝ (by
            rw [(b j).tsupport_normed_eq]
            exact hz')
          change ‖fderiv ℝ (k j) z‖ * _ ≤ _
          simp [hd, a, ballDensity, hz']
    have hfm := (hv j).continuous_fderiv (by simp)
    have hRhsν := hRhs.mono_measure (Measure.restrict_le_self (s := V))
    refine ⟨hRhsν.mono' hfm.aestronglyMeasurable hbound, ?_⟩
    calc
      normLp p ν (fderiv ℝ (v j)) ≤ normLp p ν rhs :=
        ENNReal.toReal_mono hRhsν.eLpNorm_ne_top (eLpNorm_mono_ae_real hfm.aestronglyMeasurable hbound)
      _ ≤ normLp p volume rhs :=
        ENNReal.toReal_mono hRhs.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ (2 * D) * B := by
        change lpNorm (D • (W + avg)) (exponent p) volume ≤ _
        rw [lpNorm_const_smul]
        simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hD]
        have hadd := lpNorm_add_le (g := avg) hW hp₁'
        calc
          D * lpNorm (W + avg) (exponent p) volume ≤
              D * (normLp p volume W + normLp p volume avg) :=
            mul_le_mul_of_nonneg_left hadd hD.le
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hWnorm hD.le,
              mul_le_mul_of_nonneg_left (havg.2.trans hWnorm) hD.le]
  · intro j
    have hkK (z) : k j z ≤ (∫ y, b j y)⁻¹ := by
      change (b j).normed volume z ≤ _
      rw [ContDiffBump.normed_def, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (b j).integral_pos.le) ((b j).le_one)
    have hvb := mollify_contraction (b j).continuous_normed.measurable (b j).integrable_normed
      (b j).nonneg_normed hkK (hmass j) hp₁ hgi hgp
    refine ⟨hvb.1.mono_measure Measure.restrict_le_self, ?_⟩
    rw [← hgNorm]
    exact (ENNReal.toReal_mono hvb.1.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hvb.2
  · let M := lpNorm g ⊤ volume
    have hMg := ae_le_lpNorm_exponent_top hgt
    have hMu : ∀ᵐ x ∂ν, ‖u x‖ ≤ M := by
      filter_upwards [ae_restrict_mem hmV, ae_restrict_of_ae hMg] with x hx hm
      simpa [g, indicator_of_mem (show x ∈ U from Metric.ball_subset_ball (by linarith) hx)] using hm
    have hMv (j) (x) : ‖v j x‖ ≤ M := by
      unfold v
      rw [convolution_def, ← show (∫ z, k j z * M) = M by rw [integral_mul_const, hmass, one_mul]]
      apply norm_integral_le_of_norm_le ((b j).integrable_normed.mul_const M)
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hMg] with z hz
      rw [lsmul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ((b j).nonneg_normed (x := z))]
      exact mul_le_mul_of_nonneg_left hz ((b j).nonneg_normed z)
    have htr : Tendsto (fun j => (b j).rOut) atTop (𝓝 0) := by
      have ht := (tendsto_const_div_atTop_nhds_zero_nat (R / 4)).comp
        (tendsto_add_atTop_nat 1)
      simpa [b, localBump, r, Nat.cast_add] using ht.const_mul 2
    have ht := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable htr
      (K := 2) (.of_forall fun j => le_rfl) hgi.locallyIntegrable
    apply mollify_ae_limit (hu.mono_measure hνμ) (fun j => (hv j).continuous) hMv hMu
    filter_upwards [ae_restrict_mem hmV, ae_restrict_of_ae ht] with x hx hxlim
    simpa [v, k, g, indicator_of_mem (show x ∈ U from Metric.ball_subset_ball (by linarith) hx)]
      using hxlim

end BoundaryLayers
