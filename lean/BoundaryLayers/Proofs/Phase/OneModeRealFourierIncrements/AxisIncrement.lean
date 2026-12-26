/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Axis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Modal increments, NOTE §5.
The spatial projection uses the lifted differential operator of SZ17 L565–585. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace BoundaryLayers

private theorem normal_norm {d m : ℕ} (v : Point d) (f : PhaseVec (Fin m)) :
    ‖phaseNormal v f‖ = ‖v‖ * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq v,
    EuclideanSpace.norm_sq_eq f, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [phaseNormal, Complex.norm_real, mul_pow]

private theorem contract_norm {d m : ℕ} (v : Point d) (e : PhaseGrad d m) :
    ‖phaseContract v e‖ ≤ ‖v‖ * ‖e‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq v,
    EuclideanSpace.norm_sq_eq e, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change ‖∑ i : Fin d, (v i : ℂ) * e (i,j)‖ ^ 2 ≤ _
  have h := norm_sum_le (Finset.univ : Finset (Fin d)) (fun i => (v i : ℂ) * e (i,j))
  simp only [norm_mul, Complex.norm_real] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)


private def symbol (p a t : ℝ) : ℂ :=
  (p : ℂ) / ((p : ℂ) - (↑(2 * Real.pi * t - a) : ℂ) * Complex.I)

private theorem denom_ne (p x : ℝ) (hp : 0 < p) :
    (p : ℂ) - (x : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private theorem symbol_sq (p a t : ℝ) (hp : 0 < p) :
    ‖symbol p a t‖ ^ 2 = (1 + ((2 * Real.pi * t - a) / p) ^ 2)⁻¹ := by
  rw [symbol, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm]
  simp [Complex.normSq_apply]
  field_simp
  ring

private theorem symbol_cont (p a : ℝ) (hp : 0 < p) :
    Continuous (symbol p a) := by
  unfold symbol
  apply continuous_const.div (by fun_prop)
  intro t
  exact denom_ne p _ hp

private theorem symbol_L2 (p a : ℝ) (hp : 0 < p) :
    MemLp (symbol p a) 2 volume ∧ lpNorm (symbol p a) 2 volume = Real.sqrt (p / 2) := by
  let b : ℝ := 2 * Real.pi / p
  have hb : 0 < b := by dsimp [b]; positivity
  let g : ℝ → ℝ := fun x => (1 + x ^ 2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq
  have hgb : Integrable (fun t => g (b * t + -(a / p))) :=
    (hg.comp_add_right _).comp_mul_left' hb.ne'
  have he : (fun t => ‖symbol p a t‖ ^ 2) = fun t => g (b * t + -(a / p)) := by
    funext t
    rw [symbol_sq p a t hp]
    dsimp [g, b]
    ring_nf
  have hm := (memLp_two_iff_integrable_sq_norm (symbol_cont p a hp).aestronglyMeasurable).2
    (he ▸ hgb)
  refine ⟨hm, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hm.aestronglyMeasurable]
  norm_num [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, he, Measure.integral_comp_mul_left
    (fun x => g (x + -(a / p))), integral_add_right_eq_self]
  rw [← Real.sqrt_div hp.le, abs_inv, smul_eq_mul]
  rw [show (∫ x, g x) = Real.pi from integral_univ_inv_one_add_sq, abs_of_pos hb]
  congr 1
  dsimp [b]
  field_simp


private theorem symbol_le_one (p a t : ℝ) (hp : 0 < p) :
    ‖symbol p a t‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [symbol_sq p a t hp]
  norm_num
  apply inv_le_one_of_one_le₀
  linarith [sq_nonneg ((2 * Real.pi * t - a) / p)]

-- The exact resolvent difference also gives the derivative-scale bound,
-- without exchanging a depth integral with an integral over translations.
private theorem symbol_diff (p a t u : ℝ) (hp : 0 < p) (hu : 0 < u) :
    ‖symbol p a (t + u) - symbol p a t‖ ≤ (2 * Real.pi * u / p) * ‖symbol p a t‖ := by
  have h : symbol p a (t + u) - symbol p a t =
      (↑(2 * Real.pi * u / p) : ℂ) * Complex.I * symbol p a (t + u) * symbol p a t := by
    let z : ℂ := (p : ℂ) - (↑(2 * Real.pi * t - a) : ℂ) * Complex.I
    let w : ℂ := (p : ℂ) - (↑(2 * Real.pi * (t + u) - a) : ℂ) * Complex.I
    have hz : z ≠ 0 := denom_ne p _ hp
    have hw : w ≠ 0 := denom_ne p _ hp
    have hzw : z - w = (↑(2 * Real.pi * u) : ℂ) * Complex.I := by
      dsimp [z, w]
      push_cast
      ring
    change (p : ℂ) / w - (p : ℂ) / z = _ * ((p : ℂ) / w) * ((p : ℂ) / z)
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast
    field_simp [hz, hw, hpC]
    push_cast at hzw
    linear_combination hzw
  rw [h]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    abs_of_pos (show 0 < 2 * Real.pi * u / p by positivity)]
  calc
    _ ≤ (2 * Real.pi * u / p * 1) * ‖symbol p a t‖ := by gcongr; exact symbol_le_one p a (t + u) hp
    _ = _ := by ring

private theorem symbol_increment (p a u : ℝ) (hp : 0 < p) (hu : 0 < u) :
    LpBound 2 volume (fun t => 4 * ‖symbol p a (t + u) - symbol p a t‖)
      (8 * (1 + Real.pi) * phaseModulus p u) := by
  let f := symbol p a
  let g := symbol p (a - 2 * Real.pi * u)
  have hg : ∀ t, g t = f (t + u) := by
    intro t
    dsimp [g, f, symbol]
    congr 1
    push_cast
    ring
  obtain ⟨hf, hfN⟩ := symbol_L2 p a hp
  obtain ⟨hgM, hgN⟩ := symbol_L2 p (a - 2 * Real.pi * u) hp
  have hd := hgM.sub hf
  have hD : (fun t => 4 * ‖f (t + u) - f t‖) = (4 : ℝ) • fun t => ‖(g - f) t‖ := by
    funext t
    simp [hg, Pi.sub_apply]
  have hs : Real.sqrt p > 0 := Real.sqrt_pos.2 hp
  have hroot : Real.sqrt (p / 2) ≤ Real.sqrt p := by
    apply Real.sqrt_le_sqrt
    linarith
  have hbig := lpNorm_sub_le hgM (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (g := f)
  have hsmall : lpNorm (g - f) 2 volume ≤ (2 * Real.pi * u / p) * lpNorm f 2 volume := by
    have hM := hf.norm.const_smul (2 * Real.pi * u / p)
    have hle := lpNorm_mono_real hM (f := g - f) (fun t => by
      simpa [Pi.sub_apply, hg] using symbol_diff p a t u hp hu)
    rw [lpNorm_const_smul, lpNorm_norm hf.aestronglyMeasurable] at hle
    change _ ≤ ‖2 * Real.pi * u / p‖ * _ at hle
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < 2 * Real.pi * u / p by positivity)] at hle
    exact hle
  rw [hD]
  have hExp : exponent 2 = 2 := by norm_num [exponent]
  refine ⟨by rw [hExp]; exact hd.norm.const_smul (4 : ℝ), ?_⟩
  rw [normLp, hExp, lpNorm_const_smul, lpNorm_norm hd.aestronglyMeasurable]
  change ‖(4 : ℝ)‖ * lpNorm (g - f) 2 volume ≤ _
  rw [show ‖(4 : ℝ)‖ = 4 by norm_num]
  rw [phaseModulus, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · change lpNorm g 2 volume = _ at hgN
    change lpNorm f 2 volume = _ at hfN
    rw [hfN, hgN] at hbig
    nlinarith [Real.pi_pos, Real.sqrt_nonneg p]
  · change lpNorm f 2 volume = _ at hfN
    rw [hfN] at hsmall
    have hmul : 2 * Real.pi * u / p * Real.sqrt (p / 2) ≤ 2 * Real.pi * u / Real.sqrt p := by
      calc
        _ ≤ 2 * Real.pi * u / p * Real.sqrt p := by gcongr
        _ = _ := by
          field_simp
          nlinarith [Real.sq_sqrt hp.le]
    have hh := hsmall.trans hmul
    rw [show 2 * Real.pi * u / Real.sqrt p = 2 * Real.pi * (u / Real.sqrt p) by ring] at hh
    nlinarith [show 0 ≤ u / Real.sqrt p by positivity]


private theorem symbol_re (p a t : ℝ) :
    (symbol p a t).re = p ^ 2 / (p ^ 2 + (2 * Real.pi * t - a) ^ 2) := by
  simp [symbol, Complex.div_re, Complex.normSq_apply, pow_two]
  ring_nf

private theorem symbol_im (p a t : ℝ) :
    (symbol p a t).im = p * (2 * Real.pi * t - a) /
      (p ^ 2 + (2 * Real.pi * t - a) ^ 2) := by
  simp [symbol, Complex.div_im, Complex.normSq_apply, pow_two]
  ring_nf

private theorem tensor_norm {d m : ℕ} (v w : Point d) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (e : PhaseGrad d m) :
    ‖phaseNormal v (phaseContract w e)‖ ≤ ‖e‖ := by
  rw [normal_norm, hv, one_mul]
  simpa [hw] using contract_norm w e

private theorem two_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z w : ℂ) (X Y : E) (B : ℝ) (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) :
    ‖(z.re • X - z.im • Y) - (w.re • X - w.im • Y)‖ ≤ 2 * ‖z - w‖ * B := by
  have he : (z.re • X - z.im • Y) - (w.re • X - w.im • Y) =
      (z - w).re • X - (z - w).im • Y := by
    rw [Complex.sub_re, Complex.sub_im, sub_smul, sub_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖(z - w).re • X‖ + ‖(z - w).im • Y‖ := norm_sub_le _ _
    _ ≤ ‖z - w‖ * B + ‖z - w‖ * B := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_im_le_norm _
    _ = _ := by ring


private theorem proj_expansion {d m : ℕ} (n v w : Point d) (p x : ℝ)
    (hp : 0 < p) (hw : w = p • v - x • n) (hwn : ‖w‖ ^ 2 = p ^ 2 + x ^ 2)
    (e : PhaseGrad d m) :
    (‖w‖ ^ 2)⁻¹ • phaseNormal w (phaseContract w e) =
      phaseNormal n (phaseContract n e) +
        ((p ^ 2 / (p ^ 2 + x ^ 2)) •
          (phaseNormal v (phaseContract v e) - phaseNormal n (phaseContract n e)) -
        (p * x / (p ^ 2 + x ^ 2)) •
          (phaseNormal v (phaseContract n e) + phaseNormal n (phaseContract v e))) := by
  have hpos : 0 < p ^ 2 + x ^ 2 := by positivity
  rw [hwn, hw]
  ext ⟨i,j⟩
  simp only [phaseNormal, phaseContract, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_pow]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hC : (p : ℂ) ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hpos.ne'
  field_simp [hC]
  ring

private theorem flux_expansion {d m : ℕ} (n v w : Point d) (p x : ℝ)
    (hp : 0 < p) (hw : w = p • v - x • n) (hwn : ‖w‖ ^ 2 = p ^ 2 + x ^ 2)
    (q : PhaseVec (Fin m)) :
    (Complex.I * (p / ‖w‖ ^ 2 : ℝ)) • phaseNormal w q =
      Complex.I • ((p ^ 2 / (p ^ 2 + x ^ 2)) • phaseNormal v q -
        (p * x / (p ^ 2 + x ^ 2)) • phaseNormal n q) := by
  have hpos : 0 < p ^ 2 + x ^ 2 := by positivity
  rw [hwn, hw]
  ext ⟨i,j⟩
  simp only [phaseNormal, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
  have hC : (p : ℂ) ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp [hC]


public theorem PhaseAxisIncrement.proof : PhaseAxisIncrement.Stmt := by
  refine ⟨8 * (1 + Real.pi), by positivity, ?_⟩
  intro d n hn k u hu hk
  by_cases hzero : k = 0
  · subst k
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
    · have hnon : 0 ≤ phaseP n (0 : PhaseMode d) := norm_nonneg _
      have hmod : 0 ≤ phaseModulus (phaseP n (0 : PhaseMode d)) u := by
        unfold phaseModulus
        positivity
      exact ⟨MemLp.zero, by simp [normLp, show 0 ≤ 8 * (1 + Real.pi) *
        phaseModulus (phaseP n (0 : PhaseMode d)) u by positivity]⟩
    · intro m t e f q
      simp [phaseProj, phaseAxisF, phaseAxisR, phaseXi]
  let p := phaseP n k
  let a := phaseA n k
  let v := p⁻¹ • project n (phaseFreq k)
  have hp : 0 < p := hk hzero
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    change p⁻¹ * p = 1
    exact inv_mul_cancel₀ hp.ne'
  have hnV : inner ℝ v n = 0 := by
    dsimp [v]
    rw [real_inner_smul_left, project, inner_sub_left, real_inner_smul_left,
      real_inner_comm (phaseFreq k) n, real_inner_self_eq_norm_sq, hn]
    ring
  have hw (t : ℝ) : phaseXi n k t = p • v - (2 * Real.pi * t - a) • n := by
    rw [phaseXi, ite_eq_right hzero]
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, project]
    change phaseFreq k - (2 * Real.pi * t) • n =
      phaseFreq k - a • n - (2 * Real.pi * t - a) • n
    module
  have hnorm (t : ℝ) :
      ‖phaseXi n k t‖ ^ 2 = p ^ 2 + (2 * Real.pi * t - a) ^ 2 := by
    rw [hw, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      hnV, norm_smul, hv, norm_smul, hn]
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨fun t => 4 * ‖symbol p a (t + u) - symbol p a t‖,
    fun t => by positivity, symbol_increment p a u hp hu, ?_⟩
  intro m t e f q
  have hProj (s : ℝ) (y : PhaseGrad d m) :
      phaseProj n k s y = phaseNormal n (phaseContract n y) +
        ((symbol p a s).re •
          (phaseNormal v (phaseContract v y) - phaseNormal n (phaseContract n y)) -
        (symbol p a s).im •
          (phaseNormal v (phaseContract n y) + phaseNormal n (phaseContract v y))) := by
    rw [symbol_re, symbol_im, phaseProj]
    exact proj_expansion n v _ p _ hp (hw s) (hnorm s) y
  have hR (s : ℝ) :
      phaseAxisR n k s q = Complex.I • ((symbol p a s).re • phaseNormal v q -
        (symbol p a s).im • phaseNormal n q) := by
    rw [symbol_re, symbol_im, phaseAxisR]
    exact flux_expansion n v _ p _ hp (hw s) (hnorm s) q
  have hP (y : PhaseGrad d m) :
      ‖phaseProj n k (t + u) y - phaseProj n k t y‖ ≤
        4 * ‖symbol p a (t + u) - symbol p a t‖ * ‖y‖ := by
    rw [hProj, hProj, add_sub_add_left_eq_sub]
    have hX : ‖phaseNormal v (phaseContract v y) -
        phaseNormal n (phaseContract n y)‖ ≤ 2 * ‖y‖ := by
      calc
        _ ≤ ‖phaseNormal v (phaseContract v y)‖ +
            ‖phaseNormal n (phaseContract n y)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [tensor_norm v v hv hv y, tensor_norm n n hn hn y]
    have hY : ‖phaseNormal v (phaseContract n y) +
        phaseNormal n (phaseContract v y)‖ ≤ 2 * ‖y‖ := by
      calc
        _ ≤ ‖phaseNormal v (phaseContract n y)‖ +
            ‖phaseNormal n (phaseContract v y)‖ := norm_add_le _ _
        _ ≤ _ := by linarith [tensor_norm v n hv hn y, tensor_norm n v hn hv y]
    exact (two_coeff _ _ _ _ _ hX hY).trans_eq (by ring)
  refine ⟨hP e, ?_, ?_⟩
  · unfold phaseAxisF
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    simpa [normal_norm, hn] using hP (phaseNormal n f)
  · rw [hR, hR, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
    have hX : ‖phaseNormal v q‖ ≤ ‖q‖ := by simp [normal_norm, hv]
    have hY : ‖phaseNormal n q‖ ≤ ‖q‖ := by simp [normal_norm, hn]
    exact (two_coeff _ _ _ _ _ hX hY).trans (by
      gcongr
      linarith [norm_nonneg (symbol p a (t + u) - symbol p a t)])

end BoundaryLayers
