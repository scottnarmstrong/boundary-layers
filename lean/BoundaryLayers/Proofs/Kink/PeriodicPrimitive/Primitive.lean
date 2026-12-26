/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Cells
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Normalized periodic primitive for the laminate. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

private abbrev I (g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, g x

private theorem int_mono {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x, u x ≤ v x) : I u ≤ I v :=
  intervalIntegral.integral_mono_on zero_le_one (hu.intervalIntegrable _ _)
    (hv.intervalIntegrable _ _) (fun x _ => h x)

private theorem cosine_integrals :
    I Kink.cosine = 0 ∧ I (fun x => Kink.cosine x ^ 2) = 1 / 2 := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · unfold I Kink.cosine
    rw [intervalIntegral.integral_comp_mul_left _ hp]
    simp [integral_cos]
  · unfold I Kink.cosine
    change (∫ x in (0 : ℝ)..1, (fun y => Real.cos y ^ 2) (2 * Real.pi * x)) = _
    rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y ^ 2) hp]
    simp [integral_cos_sq, smul_eq_mul]
    field_simp

private theorem harmonic_estimates
    (ha : ∀ x, (49 / 50 : ℝ) ≤ Kink.scalar x ∧ Kink.scalar x ≤ 51 / 50)
    (hc : Continuous Kink.scalar) :
    let J := I (fun x => 1 / Kink.scalar x)
    let h := J⁻¹
    (49 / 50 : ℝ) ≤ h ∧ h ≤ 51 / 50 ∧ h * J = 1 ∧
      (1 / 150 : ℝ) ≤ 50 * (1 - h) ∧ 50 * (1 - h) ≤ 1 / 98 := by
  dsimp only
  let J := I (fun x => 1 / Kink.scalar x)
  let h := J⁻¹
  change 49 / 50 ≤ h ∧ h ≤ 51 / 50 ∧ h * J = 1 ∧
    1 / 150 ≤ 50 * (1 - h) ∧ 50 * (1 - h) ≤ 1 / 98
  have hp (x : ℝ) : 0 < Kink.scalar x := lt_of_lt_of_le (by norm_num) (ha x).1
  have hi : Continuous (fun x => 1 / Kink.scalar x) :=
    continuous_const.div hc (fun x => (hp x).ne')
  have jl : 50 / 51 ≤ J := by
    have H := int_mono (continuous_const (y := (50 / 51 : ℝ))) hi (fun x => by
      apply (le_div_iff₀ (hp x)).2
      linarith [(ha x).2])
    simpa [I, J] using H
  have ju : J ≤ 50 / 49 := by
    have H := int_mono hi (continuous_const (y := (50 / 49 : ℝ))) (fun x => by
      apply (div_le_iff₀ (hp x)).2
      linarith [(ha x).1])
    simpa [I, J] using H
  have jp : 0 < J := lt_of_lt_of_le (by norm_num) jl
  have hj : h * J = 1 := inv_mul_cancel₀ jp.ne'
  have hl : 49 / 50 ≤ h := by
    change _ ≤ J⁻¹
    rw [← one_div]
    apply (le_div_iff₀ jp).2
    linarith
  have hu : h ≤ 51 / 50 := by
    change J⁻¹ ≤ _
    rw [← one_div]
    apply (div_le_iff₀ jp).2
    linarith
  have cc : Continuous Kink.cosine := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  let k := fun x => Kink.cosine x ^ 2 / Kink.scalar x
  have ck : Continuous k := (cc.pow 2).div hc (fun x => (hp x).ne')
  have kl : 25 / 51 ≤ I k := by
    have H := int_mono ((cc.pow 2).div_const (51 / 50)) ck (fun x => by
      change Kink.cosine x ^ 2 / (51 / 50) ≤ Kink.cosine x ^ 2 / Kink.scalar x
      exact div_le_div_of_nonneg_left (sq_nonneg _) (hp x) (ha x).2)
    change I (fun x => Kink.cosine x ^ 2 / (51 / 50)) ≤ I k at H
    rw [show I (fun x => Kink.cosine x ^ 2 / (51 / 50)) =
      (I (fun x => Kink.cosine x ^ 2)) / (51 / 50) from intervalIntegral.integral_div _ _,
      cosine_integrals.2] at H
    linarith
  have ku : I k ≤ 25 / 49 := by
    have H := int_mono ck ((cc.pow 2).div_const (49 / 50)) (fun x => by
      change Kink.cosine x ^ 2 / Kink.scalar x ≤ Kink.cosine x ^ 2 / (49 / 50)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (ha x).1)
    change I k ≤ I (fun x => Kink.cosine x ^ 2 / (49 / 50)) at H
    rw [show I (fun x => Kink.cosine x ^ 2 / (49 / 50)) =
      (I (fun x => Kink.cosine x ^ 2)) / (49 / 50) from intervalIntegral.integral_div _ _,
      cosine_integrals.2] at H
    linarith
  have jform : J = 1 + I k / 2500 := by
    calc
      J = I (fun x => (1 - Kink.cosine x / 50) + k x / 2500) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [k]
        field_simp [(hp x).ne']
        unfold Kink.scalar
        ring
      _ = _ := by
        unfold I
        have h₁ : IntervalIntegrable (fun x => 1 - Kink.cosine x / 50) volume 0 1 :=
          (continuous_const.sub (cc.div_const _)).intervalIntegrable _ _
        have h₂ : IntervalIntegrable (fun x => k x / 2500) volume 0 1 :=
          (ck.div_const _).intervalIntegrable _ _
        have h₃ : IntervalIntegrable (fun x => Kink.cosine x / 50) volume 0 1 :=
          (cc.div_const _).intervalIntegrable _ _
        rw [intervalIntegral.integral_add h₁ h₂,
          intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) h₃]
        simp [intervalIntegral.integral_div, show (∫ x in (0 : ℝ)..1, Kink.cosine x) = 0 from cosine_integrals.1]
  have hone : h ≤ 1 := by
    change J⁻¹ ≤ 1
    rw [← one_div]
    apply (div_le_iff₀ jp).2
    linarith
  have he : 50 * (1 - h) = h * I k / 50 := by
    rw [jform] at hj
    linarith only [show h * (1 + I k / 2500) = 1 from hj]
  refine ⟨hl, hu, inv_mul_cancel₀ jp.ne', ?_, ?_⟩
  · rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr kl)]
  · rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hone) (show 0 ≤ I k by linarith)]

private theorem sine_moment {f : ℝ → ℝ} {h : ℝ}
    (hf : Continuous f) (hper : Function.Periodic f 1)
    (ha : ∀ x, Kink.scalar x ≠ 0)
    (hc : Continuous Kink.scalar)
    (hd : ∀ x, HasDerivAt f (h / Kink.scalar x - 1) x)
    (hj : h * I (fun x => 1 / Kink.scalar x) = 1) :
    2 * Real.pi * I (fun x => -f x * Kink.sine x) = 50 * (1 - h) := by
  have cc : Continuous Kink.cosine := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have cs : Continuous Kink.sine := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have cq : Continuous (fun x => h / Kink.scalar x - 1) :=
    (continuous_const.div hc ha).sub continuous_const
  have dc (x : ℝ) : HasDerivAt Kink.cosine (- (2 * Real.pi) * Kink.sine x) x := by
    unfold Kink.cosine Kink.sine
    convert (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi)) using 1 <;> try ring
    all_goals funext y; simp; ring_nf
  have cv : Continuous (fun x => -(2 * Real.pi) * Kink.sine x) :=
    continuous_const.mul cs
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) hf.continuousOn cc.continuousOn
    (fun x _ => hd x) (fun x _ => dc x)
    (cq.intervalIntegrable _ _) (cv.intervalIntegrable _ _)
  have he : f 1 = f 0 := by simpa using hper 0
  simp only [Kink.cosine, mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero,
    he, sub_self, mul_one, zero_sub] at H
  have H₁ : 2 * Real.pi * I (fun x => -f x * Kink.sine x) =
      I (fun x => f x * (-(2 * Real.pi) * Kink.sine x)) := by
    unfold I
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have H₂ : I (fun x => (h / Kink.scalar x - 1) * Kink.cosine x) =
      50 * (h - 1) := by
    have chi : Continuous (fun x => h / Kink.scalar x) := continuous_const.div hc ha
    have heq : I (fun x => h / Kink.scalar x) = 1 := by
      calc
        I (fun x => h / Kink.scalar x) = h * I (fun x => 1 / Kink.scalar x) := by
          unfold I
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x _
          ring
        _ = 1 := hj
    calc
      _ = I (fun x => 50 * (h - h / Kink.scalar x) - Kink.cosine x) := by
        apply intervalIntegral.integral_congr
        intro x _
        field_simp [ha x]
        unfold Kink.scalar
        ring
      _ = _ := by
        unfold I at *
        have hcont : Continuous (fun x => 50 * (h - h / Kink.scalar x)) :=
          continuous_const.mul (continuous_const.sub chi)
        rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) (cc.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (intervalIntegrable_const (c := h)) (chi.intervalIntegrable _ _),
          heq, show (∫ x in (0 : ℝ)..1, Kink.cosine x) = 0 from cosine_integrals.1]
        simp
  rw [H₁]
  change I (fun x => f x * (-(2 * Real.pi) * Kink.sine x)) =
    -I (fun x => (h / Kink.scalar x - 1) * Kink.cosine x) at H
  rw [H, H₂]
  ring

/-- Normalized periodic laminate corrector with rational bounds. -/
theorem KinkPrimitive.of_inputs (hcoeff : KinkCoefficient.Stmt) : KinkPrimitive.Stmt := by
  obtain ⟨ha, hs, hp, _⟩ := hcoeff
  have apos (r : ℝ) : 0 < Kink.scalar r := lt_of_lt_of_le (by norm_num) (ha r).1
  let J := I (fun x => 1 / Kink.scalar x)
  let h := J⁻¹
  obtain ⟨hl, hu, hj, hml, hmu⟩ := harmonic_estimates ha hs.continuous
  change 49 / 50 ≤ h at hl
  change h ≤ 51 / 50 at hu
  change h * J = 1 at hj
  let q := fun r => h / Kink.scalar r - 1
  have qs : ContDiff ℝ ∞ q :=
    (contDiff_const.div hs (fun r => (apos r).ne')).sub contDiff_const
  have qp : Function.Periodic q 1 := fun r => by simp [q, hp r]
  have qb (r : ℝ) : |q r| ≤ 2 / 49 := by
    have low : 49 / 51 ≤ h / Kink.scalar r := by
      apply (le_div_iff₀ (apos r)).2
      linarith [(ha r).2]
    have high : h / Kink.scalar r ≤ 51 / 49 := by
      apply (div_le_iff₀ (apos r)).2
      linarith [(ha r).1]
    exact abs_le.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have qmean : I q = 0 := by
    unfold I q
    have ci : Continuous (fun x => h / Kink.scalar x) :=
      continuous_const.div hs.continuous (fun r => (apos r).ne')
    rw [intervalIntegral.integral_sub (ci.intervalIntegrable _ _) (intervalIntegrable_const (c := (1 : ℝ)))]
    have H : (∫ x in (0 : ℝ)..1, h / Kink.scalar x) = h * J := by
      unfold J I
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring
    rw [H, hj]
    simp
  let F : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, q s
  have Fd (r : ℝ) : HasDerivAt F (q r) r :=
    intervalIntegral.integral_hasDerivAt_right (qs.continuous.intervalIntegrable _ _)
      qs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter qs.continuous.continuousAt
  have Fs : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun r => (Fd r).differentiableAt, ?_⟩
    rw [show deriv F = q from funext fun r => (Fd r).deriv]
    exact qs
  have Fp : Function.Periodic F 1 := by
    intro r
    change (∫ s in (0 : ℝ)..r + 1, q s) = _
    rw [qp.intervalIntegral_add_eq_add 0 r (fun a b => qs.continuous.intervalIntegrable a b),
      zero_add, show (∫ s in (0 : ℝ)..1, q s) = 0 from qmean, add_zero]
  let f := fun r => F r - I F
  have fs : ContDiff ℝ ∞ f := Fs.sub contDiff_const
  have fp : Function.Periodic f 1 := fun r => by simp [f, Fp r]
  have fd (r : ℝ) : HasDerivAt f (q r) r := (Fd r).sub_const _
  have fm : I f = 0 := by
    unfold I f
    rw [intervalIntegral.integral_sub (Fs.continuous.intervalIntegrable _ _)
      (intervalIntegrable_const (c := I F))]
    simp [I]
  have fb_unit (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |f r| ≤ 2 / 49 := by
    have H : I (fun s => f r - f s) = f r := by
      unfold I
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := f r))
        (fs.continuous.intervalIntegrable _ _),
        show (∫ s in (0 : ℝ)..1, f s) = 0 from fm]
      simp
    rw [← H, ← Real.norm_eq_abs]
    unfold I
    have B := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 2 / 49) (f := fun s => f r - f s) (by
        intro s hs'
        have hs₁ : s ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at hs'
          exact Ioc_subset_Icc_self hs'
        have M := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
          (fun x _ => (fd x).differentiableAt)
          (fun x _ => by rw [(fd x).deriv, Real.norm_eq_abs]; exact qb x)
          hs₁ hr
        have D : ‖r - s‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hr.1, hs₁.2], by linarith [hr.2, hs₁.1]⟩
        exact M.trans (by linarith))
    simpa using B
  have fb (r : ℝ) : |f r| ≤ 2 / 49 := by
    have H : f (Int.fract r) = f r := by
      simpa only [Int.fract, mul_one] using fp.sub_int_mul_eq ⌊r⌋ (x := r)
    rw [← H]
    exact fb_unit _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have M := sine_moment fs.continuous fp (fun r => (apos r).ne') hs.continuous fd hj
  refine ⟨f, h, fs, fp, fm, hl, hu, fun r => ⟨(fd r).deriv, fb r, ?_⟩, ?_, ?_⟩
  · rw [(fd r).deriv]
    exact qb r
  · rw [show (2 * Real.pi * ∫ r in (0 : ℝ)..1, -f r * Kink.sine r) = _ from M]
    exact hml
  · rw [show (2 * Real.pi * ∫ r in (0 : ℝ)..1, -f r * Kink.sine r) = _ from M]
    exact hmu

end BoundaryLayers
