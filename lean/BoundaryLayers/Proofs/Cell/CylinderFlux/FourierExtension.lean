/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Cylinder
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Cell.Fourier.Main
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The solenoidal Fourier extension in PROOF §7.5, replacing SZ17 L1629–1650.

The real part of the complex series gives the real flux. The cutoff acts on the
frequency-scaled depth, so all derivatives extend across the boundary.
Minkowski's inequality reduces the weighted estimate to the Gamma integral for
each mode. The resulting polynomial weight is controlled by Fourier decay.
-/

public section

open MeasureTheory Set Filter Complex
open scoped BigOperators ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers
namespace CylinderFourier

private def cutoff (s : ℝ) : ℂ := (Real.smoothTransition (2 - 2 * s) : ℝ)

private def profile (q : ℂ) : ℂ := Complex.exp q * cutoff q.re

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private theorem profile_smooth : ContDiff ℝ ∞ profile :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).mul (cutoff_smooth.comp Complex.reCLM.contDiff)

private theorem cutoff_one {s : ℝ} (h : s ≤ 1 / 2) : cutoff s = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

private theorem cutoff_zero {s : ℝ} (h : 1 ≤ s) : cutoff s = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]

private theorem profile_eq_exp {q : ℂ} (h : q.re < 1 / 2) :
    profile =ᶠ[𝓝 q] Complex.exp := by
  filter_upwards [Complex.continuous_re.continuousAt.eventually_lt continuousAt_const h] with z hz
  simp [profile, cutoff_one hz.le]

private theorem exp_deriv_norm (r : ℕ) (q : ℂ) :
    ‖iteratedFDeriv ℝ r Complex.exp q‖ = Real.exp q.re := by
  have h : ContDiffAt ℂ r Complex.exp q := Complex.contDiff_exp.contDiffAt
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.norm_exp]

private theorem cutoff_bound (r : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ s, ‖iteratedFDeriv ℝ r cutoff s‖ ≤ M := by
  have hc : Continuous fun s => ‖iteratedFDeriv ℝ r cutoff s‖ :=
    (cutoff_smooth.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) 2) hc.continuousOn
  refine ⟨max 1 M, le_max_left .., fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 2
  · exact (hM (mem_image_of_mem _ hs)).trans (le_max_right ..)
  have he : cutoff =ᶠ[𝓝 s] fun _ => if s < 0 then 1 else 0 := by
    by_cases h : s < 0
    · simp only [ite_eq_left h]
      filter_upwards [eventually_lt_nhds h] with y hy
      exact cutoff_one (by linarith)
    · simp only [ite_eq_right h]
      have h' : 2 < s := lt_of_not_ge fun h₂ => hs ⟨le_of_not_gt h, h₂⟩
      filter_upwards [eventually_gt_nhds h'] with y hy
      exact cutoff_zero (by linarith)
  rw [(he.iteratedFDeriv ℝ r).eq_of_nhds]
  rcases eq_or_ne r 0 with rfl | hr
  · by_cases h : s < 0 <;> simp [h]
  · rw [iteratedFDeriv_const_of_ne hr, Pi.zero_apply, norm_zero]
    exact zero_le_one.trans (le_max_left ..)

private theorem profile_bound (r : ℕ) : ∃ M > (0 : ℝ), ∀ q, ‖iteratedFDeriv ℝ r profile q‖ ≤ M := by
  choose M hM hcut using cutoff_bound
  let K := ∑ j ∈ Finset.range (r + 1),
    (r.choose j : ℝ) * Real.exp 2 * (M (r - j) * ‖Complex.reCLM‖ ^ (r - j))
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => by have := hM (r - j); positivity
  refine ⟨K + 1, by linarith, fun q => ?_⟩
  by_cases hq : q.re ≤ 2
  · have hbound (j : ℕ) :
        ‖iteratedFDeriv ℝ j (cutoff ∘ Complex.reCLM) q‖ ≤ M j * ‖Complex.reCLM‖ ^ j := by
      rw [Complex.reCLM.iteratedFDeriv_comp_right cutoff_smooth q (by simp)]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right (hcut j q.re) (pow_nonneg (norm_nonneg _) j))
    exact ((norm_iteratedFDeriv_mul_le ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ)
      (cutoff_smooth.comp Complex.reCLM.contDiff) q (n := r) (by simp)).trans
      (show _ ≤ K from Finset.sum_le_sum fun j _ => by
        rw [exp_deriv_norm]
        have he := Real.exp_le_exp.mpr hq
        have hb := hbound (r - j)
        gcongr)).trans (by linarith)
  · have he : profile =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
      filter_upwards [continuousAt_const.eventually_lt Complex.continuous_re.continuousAt
        (lt_of_not_ge hq)] with z hz
      simp [profile, cutoff_zero (by linarith : 1 ≤ z.re)]
    rw [(he.iteratedFDeriv ℝ r).eq_of_nhds]
    rcases eq_or_ne r 0 with rfl | hr
    · simpa using add_nonneg hK zero_le_one
    · rw [iteratedFDeriv_const_of_ne hr, Pi.zero_apply, norm_zero]
      linarith

private theorem lintegral_gamma {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(c * t)))) =
      ENNReal.ofReal ((1 / c) ^ s * Real.Gamma s) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => Real.exp (-t) * t ^ (s - 1)) 0 hc).2
    (by simpa only [mul_zero] using Real.GammaIntegral_convergent hs)
  have h' : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(c * t))) (Ioi 0) := by
    refine (h.const_mul (c ^ (s - 1))⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.mul_rpow hc.le (le_of_lt ht)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hc (s - 1))]
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => t ^ (s - 1) * Real.exp (-(c * t))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal h' hnon,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs hc]

private theorem depth_ae (d : ℕ) (s : ℝ) :
    ∀ᵐ x ∂liftPowerMeasure d (s - 1), 0 < x.2 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ x : Point d × ℝ ∂(torus d).prod (volume.restrict (Ioi 0)), 0 < x.2
  rw [Measure.ae_prod_iff_ae_ae (by exact measurableSet_lt measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi

private theorem exp_eLpNorm {d : ℕ} {s μ : ℝ} (hcell : torus d univ = 1)
    (hs : 0 < s) (hμ : 0 < μ) :
    eLpNorm (fun x : Point d × ℝ => Real.exp (-(μ * x.2))) 2
      (liftPowerMeasure d (s - 1)) =
      ENNReal.ofReal (((1 / (2 * μ)) ^ s * Real.Gamma s) ^ (1 / 2 : ℝ)) := by
  let f := fun x : Point d × ℝ => Real.exp (-(μ * x.2))
  have hf : Continuous f := by fun_prop
  change eLpNorm f _ _ = _
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm]
  norm_num only [ENNReal.toReal_ofNat]
  have hpow : Measurable (fun x => ‖f x‖ₑ ^ (2 : ℝ)) := hf.measurable.enorm.pow_const _
  have hi : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂liftPowerMeasure d (s - 1)) =
      ENNReal.ofReal ((1 / (2 * μ)) ^ s * Real.Gamma s) := by
    rw [liftPowerMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hpow,
      cylinderMeasure, lintegral_prod _ (by fun_prop)]
    have hfun (x : Point d) :
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1)) * ‖f (x, t)‖ₑ ^ (2 : ℝ)) =
          ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((2 * μ) * t))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change ENNReal.ofReal (t ^ (s - 1)) * ‖Real.exp (-(μ * t))‖ₑ ^ (2 : ℝ) = _
      rw [Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_nonneg
        (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _)]
      congr 2
      rw [← Real.exp_mul]
      ring_nf
    simp only [Pi.mul_apply, hfun, lintegral_gamma hs (by positivity : 0 < 2 * μ),
      lintegral_const, hcell, mul_one]
  rw [hi, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

variable {d m : ℕ}
local notation "Freq" d => (Fin d → ℤ)

private theorem lattice_nonzero {z : Freq d} (hz : z ≠ 0) : lattice z ≠ 0 := by
  intro h
  apply hz
  funext i
  exact Int.cast_eq_zero.mp (congrArg (fun x : Point d => x i) h)

private theorem project_inner (n v : Point d) (hn : ‖n‖ = 1) :
    inner ℝ n (project n v) = 0 := by
  simp [project, inner_sub_right, inner_smul_right, hn]

private theorem project_norm_le (n v : Point d) (hn : ‖n‖ = 1) :
    ‖project n v‖ ≤ ‖v‖ := by
  have hv : project n v + inner ℝ n v • n = v := sub_add_cancel _ _
  have ho : inner ℝ (project n v) (inner ℝ n v • n) = 0 := by
    rw [inner_smul_right, real_inner_comm n, project_inner n v hn, mul_zero]
  have h := congrArg (fun x : Point d => ‖x‖ ^ 2) hv
  rw [norm_add_sq_real, ho, mul_zero, add_zero] at h
  nlinarith [norm_nonneg (project n v), norm_nonneg v]

private def rate (n : Point d) (z : Freq d) : ℝ := 2 * Real.pi * ‖project n (lattice z)‖

private theorem rate_pos (n : Point d) {κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ z : Freq d, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    {z : Freq d} (hz : z ≠ 0) : 0 < rate n z := by
  have hp : 0 < ‖project n (lattice z)‖ :=
    (mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (lattice_nonzero hz)) _)).trans_le (hd z hz)
  exact mul_pos (by positivity) hp

private def phase (n : Point d) (z : Freq d) : Point d × ℝ →L[ℝ] ℂ :=
  ((innerSL ℝ (lattice z)).smulRight ((2 * Real.pi : ℝ) • Complex.I)).comp
    (ContinuousLinearMap.fst ℝ (Point d) ℝ) -
  (ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight (rate n z : ℂ)

private theorem phase_apply (n : Point d) (z : Freq d) (x : Point d × ℝ) :
    phase n z x = cellSymbol z x.1 - (rate n z * x.2 : ℝ) := by
  simp only [phase, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, cellSymbol, Complex.real_smul,
    Complex.ofReal_mul]
  ring

private theorem phase_re (n : Point d) (z : Freq d) (x : Point d × ℝ) :
    (phase n z x).re = -(rate n z * x.2) := by
  simp [phase_apply, cellSymbol, Complex.mul_re]

private theorem phase_norm_le (n : Point d) (hn : ‖n‖ = 1) (z : Freq d) :
    ‖phase n z‖ ≤ (4 * Real.pi) * cellWeight z := by
  have hRate : rate n z ≤ (2 * Real.pi) * ‖lattice z‖ :=
    mul_le_mul_of_nonneg_left (project_norm_le n (lattice z) hn) (by positivity)
  have hRate₀ : 0 ≤ rate n z := by unfold rate; positivity
  have hA :
      ‖((innerSL ℝ (lattice z)).smulRight ((2 * Real.pi : ℝ) • Complex.I)).comp
          (ContinuousLinearMap.fst ℝ (Point d) ℝ)‖ ≤ ‖lattice z‖ * (2 * Real.pi) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ (Point d) ℝ)
      (mul_nonneg (norm_nonneg _) (by positivity : 0 ≤ 2 * Real.pi))
  have hB :
      ‖(ContinuousLinearMap.snd ℝ (Point d) ℝ).smulRight (rate n z : ℂ)‖ ≤ rate n z := by
    rw [ContinuousLinearMap.norm_smulRight_apply, Complex.norm_real, Real.norm_of_nonneg hRate₀]
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le ℝ (Point d) ℝ) hRate₀ |>.trans_eq (one_mul _)
  have h := (norm_sub_le _ _).trans (add_le_add hA hB)
  change ‖phase n z‖ ≤ ‖lattice z‖ * (2 * Real.pi) + rate n z at h
  unfold cellWeight
  linarith [Real.pi_pos]

private theorem rate_moment (n : Point d) {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hs₁ : s ≤ 1)
    (hd : ∀ z : Freq d, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    {z : Freq d} (hz : z ≠ 0) :
    ((1 / (2 * rate n z)) ^ s * Real.Gamma s) ^ (1 / 2 : ℝ) ≤
      Real.Gamma s ^ (1 / 2 : ℝ) * κ ^ (-s / 2) * cellWeight z := by
  have hr := rate_pos n hκ hd hz
  have hl := norm_pos_iff.mpr (lattice_nonzero hz)
  have hlow : κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ 2 * rate n z := calc
    _ ≤ ‖project n (lattice z)‖ := hd z hz
    _ ≤ _ := by
      unfold rate
      nlinarith [Real.pi_gt_three, norm_nonneg (project n (lattice z)),
        mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (norm_nonneg (project n (lattice z)))]
  have hinv : 1 / (2 * rate n z) ≤ κ⁻¹ * ‖lattice z‖ ^ 2 := by
    rw [one_div, ← inv_inv (κ⁻¹ * ‖lattice z‖ ^ 2)]
    refine inv_anti₀ (by positivity) ?_
    rw [mul_inv, inv_inv, ← Real.rpow_two, ← Real.rpow_neg hl.le]
    exact hlow
  have hweight : ‖lattice z‖ ^ s ≤ cellWeight z := calc
    _ ≤ cellWeight z ^ s :=
      Real.rpow_le_rpow hl.le (by unfold cellWeight; linarith) hs.le
    _ ≤ cellWeight z ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by unfold cellWeight; linarith [norm_nonneg (lattice z)]) hs₁
    _ = _ := Real.rpow_one _
  rw [Real.mul_rpow (by positivity) (Real.Gamma_nonneg_of_nonneg hs.le), ← Real.rpow_mul (by positivity)]
  calc
    _ ≤ (κ⁻¹ * ‖lattice z‖ ^ 2) ^ (s * (1 / 2)) * Real.Gamma s ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hinv (by positivity)) (by positivity)
    _ = Real.Gamma s ^ (1 / 2 : ℝ) * κ ^ (-s / 2) * ‖lattice z‖ ^ s := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hκ.le,
        ← Real.rpow_neg hκ.le, ← Real.rpow_two, ← Real.rpow_mul hl.le]
      ring_nf
    _ ≤ _ := by gcongr

section Series

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def mode (A : ℂ →L[ℝ] E) (L : X →L[ℝ] ℂ) : X → E := A ∘ profile ∘ L

private theorem mode_smooth (A : ℂ →L[ℝ] E) (L : X →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (mode A L) := A.contDiff.comp (profile_smooth.comp L.contDiff)

private theorem mode_deriv_norm (A : ℂ →L[ℝ] E) (L : X →L[ℝ] ℂ) (r : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ r (mode A L) x‖ ≤
      (‖A‖ * ‖L‖ ^ r) * ‖iteratedFDeriv ℝ r profile (L x)‖ := by
  unfold mode
  rw [A.iteratedFDeriv_comp_left (profile_smooth.comp L.contDiff).contDiffAt (by simp),
    L.iteratedFDeriv_comp_right profile_smooth x (by simp)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg A)).trans_eq ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem mode_deriv_exp (A : ℂ →L[ℝ] E) (L : X →L[ℝ] ℂ) {x : X}
    (hx : (L x).re < 1 / 2) (u : X) :
    fderiv ℝ (mode A L) x u = A (Complex.exp (L x) * L u) := by
  have hEq : mode A L =ᶠ[𝓝 x] fun y => A (Complex.exp (L y)) :=
    ((profile_eq_exp hx).comp_tendsto L.continuous.continuousAt).fun_comp A
  have h := ((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt
  rw [hEq.fderiv_eq]
  change fderiv ℝ (A ∘ Complex.exp ∘ L) x u = _
  rw [(A.hasFDerivAt.comp x h).fderiv]
  change A (L u * Complex.exp (L x)) = _
  rw [mul_comm]

private theorem mode_deriv_decay (A : ℂ →L[ℝ] E) (L : X →L[ℝ] ℂ) (r : ℕ) (x : X)
    (hx : (L x).re < 1 / 2) :
    ‖iteratedFDeriv ℝ r (mode A L) x‖ ≤
      (‖A‖ * ‖L‖ ^ r) * Real.exp (L x).re := by
  refine (mode_deriv_norm A L r x).trans_eq ?_
  rw [((profile_eq_exp hx).iteratedFDeriv ℝ r).eq_of_nhds, exp_deriv_norm]

variable {J : Type*} [CompleteSpace E]

private theorem mode_series (A : J → ℂ →L[ℝ] E) (L : J → X →L[ℝ] ℂ)
    (h : ∀ r : ℕ, Summable fun j => ‖A j‖ * ‖L j‖ ^ r) :
    let F := fun x => ∑' j, mode (A j) (L j) x
    ContDiff ℝ ∞ F ∧
      (∀ x, HasSum (fun j => mode (A j) (L j) x) (F x)) ∧
      (∀ x, HasSum (fun j => fderiv ℝ (mode (A j) (L j)) x) (fderiv ℝ F x)) ∧
      ∀ r x, HasSum (fun j => iteratedFDeriv ℝ r (mode (A j) (L j)) x)
        (iteratedFDeriv ℝ r F x) := by
  classical
  choose M hM hm using profile_bound
  let v := fun r j => (‖A j‖ * ‖L j‖ ^ r) * M r
  have hv (r : ℕ) : Summable (v r) := (h r).mul_right _
  have hb (r j x) : ‖iteratedFDeriv ℝ r (mode (A j) (L j)) x‖ ≤ v r j :=
    (mode_deriv_norm _ _ _ _).trans <|
      mul_le_mul_of_nonneg_left (hm r _) (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
  have hs : ∀ j, ContDiff ℝ ∞ (mode (A j) (L j)) := fun _ => mode_smooth _ _
  have hs0 (x : X) : Summable (fun j => mode (A j) (L j) x) :=
    Summable.of_norm_bounded (hv 0) (fun j => by simpa using hb 0 j x)
  have hb1 (j x) : ‖fderiv ℝ (mode (A j) (L j)) x‖ ≤ v 1 j := by
    simpa only [norm_iteratedFDeriv_one] using hb 1 j x
  refine ⟨contDiff_tsum hs (fun r _ => hv r) (fun r j x _ => hb r j x),
    fun x => (hs0 x).hasSum, ?_, ?_⟩
  · intro x
    rw [fderiv_tsum_apply (hv 1) (fun j => (hs j).differentiable (by simp)) hb1 (hs0 0)]
    exact (Summable.of_norm_bounded (hv 1) (fun j => hb1 j x)).hasSum
  intro r x
  rw [iteratedFDeriv_tsum_apply hs (fun k _ => hv k) (fun k j y _ => hb k j y) (by simp)]
  exact (Summable.of_norm_bounded (hv r) (fun j => hb r j x)).hasSum

end Series

private theorem eLpNorm_series {J X E : Type*} [Countable J] [MeasurableSpace X]
    [NormedAddCommGroup E] {ν : Measure X} {f : J → X → E} {F : X → E}
    (hf : ∀ j, AEStronglyMeasurable (f j) ν) (hF : AEStronglyMeasurable F ν)
    (hSum : ∀ x, HasSum (fun j => f j x) (F x))
    {b : J → ℝ} (hb : Summable b) (hn : ∀ j, 0 ≤ b j)
    (hBound : ∀ j, eLpNorm (f j) 2 ν ≤ ENNReal.ofReal (b j)) :
    eLpNorm F 2 ν ≤ ENNReal.ofReal (∑' j, b j) := by
  classical
  refine MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter (Finset J))) ?_ ?_ hF
    (ae_of_all _ fun x => hSum x)
  · refine Eventually.of_forall fun s => ?_
    simp only [← Finset.sum_apply]
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    exact (Finset.sum_le_sum fun j _ => hBound j).trans <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j)]
      exact ENNReal.ofReal_le_ofReal (hb.sum_le_tsum s (fun j _ => hn j))
  · intro s
    simp only [← Finset.sum_apply]
    exact Finset.aestronglyMeasurable_sum s (fun j _ => hf j)

private theorem eLpNorm_exp_bound {E : Type*} [NormedAddCommGroup E]
    {f : Point d × ℝ → E} (hf : Continuous f)
    {s μ M : ℝ} (hcell : torus d univ = 1) (hs : 0 < s) (hμ : 0 < μ) (hM : 0 ≤ M)
    (h : ∀ x : Point d × ℝ, 0 < x.2 → ‖f x‖ ≤ M * Real.exp (-(μ * x.2))) :
    eLpNorm f 2 (liftPowerMeasure d (s - 1)) ≤
      ENNReal.ofReal (M * ((1 / (2 * μ)) ^ s * Real.Gamma s) ^ (1 / 2 : ℝ)) := by
  refine (eLpNorm_mono_ae_real hf.aestronglyMeasurable
    ((depth_ae d s).mono fun x hx => h x hx)).trans_eq ?_
  change eLpNorm (M • fun x : Point d × ℝ => Real.exp (-(μ * x.2))) 2 _ = _
  rw [eLpNorm_const_smul, exp_eLpNorm hcell hs hμ, ← ofReal_norm, Real.norm_of_nonneg hM,
    ENNReal.ofReal_mul hM]

private def amplitude (n p : Point d) (i : Fin d) : ℂ :=
  (n i : ℂ) + (p i / ‖p‖ : ℝ) * Complex.I

private theorem dot_coords (v w : Point d) : ∑ i, v i * w i = inner ℝ v w := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem symbol_project (n v : Point d) (i : Fin d) :
    inner ℝ v (project n (basis i)) = project n v i := by
  simp only [project, inner_sub_right, inner_smul_right, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, basis, EuclideanSpace.inner_single_right, conj_trivial]
  rw [real_inner_comm v n]
  ring

private theorem amplitude_normal (n p : Point d) (hn : ‖n‖ = 1) (hp : inner ℝ n p = 0) :
    ∑ i, (n i : ℂ) * amplitude n p i = 1 := by
  have hn' : ∑ i, n i * n i = 1 := by simp [dot_coords, hn]
  have hp' : ∑ i, n i * p i = 0 := (dot_coords n p).trans hp
  apply Complex.ext
  · simpa [amplitude, Complex.mul_re, Complex.add_re] using hn'
  · simp [Complex.im_sum, Complex.mul_im, amplitude, ← mul_div_assoc, ← Finset.sum_div, hp']

private theorem amplitude_div (n : Point d) (hn : ‖n‖ = 1) (z : Freq d)
    (hp : ‖project n (lattice z)‖ ≠ 0) :
    (∑ i, amplitude n (project n (lattice z)) i *
      phase n z (project n (basis i), -n i)) = 0 := by
  let p := project n (lattice z)
  let c := 2 * Real.pi
  have hep (i : Fin d) :
      phase n z (project n (basis i), -n i) = (c * ‖p‖ * n i : ℝ) + (c * p i : ℝ) * Complex.I := by
    simp only [phase_apply, cellSymbol, symbol_project, rate, p, c, mul_neg, Complex.ofReal_neg]
    ring
  have hnn : ∑ i, n i * n i = 1 := by simp [dot_coords, hn]
  have hpp : ∑ i, p i * p i = ‖p‖ ^ 2 := by rw [dot_coords, real_inner_self_eq_norm_sq]
  have hnp : ∑ i, n i * p i = 0 := by rw [dot_coords, project_inner _ _ hn]
  have hre (i : Fin d) :
      (amplitude n p i * phase n z (project n (basis i), -n i)).re =
        c * ‖p‖ * (n i * n i) - c / ‖p‖ * (p i * p i) := by
    rw [hep]
    simp [amplitude, Complex.mul_re, Complex.mul_im]
    ring
  have him (i : Fin d) :
      (amplitude n p i * phase n z (project n (basis i), -n i)).im =
        (c + c / ‖p‖ * ‖p‖) * (n i * p i) := by
    rw [hep]
    simp [amplitude, Complex.mul_re, Complex.mul_im]
    ring
  change (∑ i, amplitude n p i * phase n z (project n (basis i), -n i)) = 0
  apply Complex.ext
  · simp only [Complex.re_sum, hre, Finset.sum_sub_distrib, ← Finset.mul_sum, hnn, hpp, mul_one,
      Complex.zero_re]
    have hp' : ‖p‖ ≠ 0 := hp
    field_simp
    ring
  · simp only [Complex.im_sum, him, ← Finset.mul_sum, hnp, mul_zero, Complex.zero_im]

private theorem amplitude_bound (n p : Point d) (hn : ‖n‖ = 1) (i : Fin d) :
    ‖amplitude n p i‖ ≤ 2 := by
  have hp : ‖p i‖ / ‖p‖ ≤ 1 :=
    div_le_one_of_le₀ (PiLp.norm_apply_le p i) (norm_nonneg p)
  have hni : ‖n i‖ ≤ 1 := (PiLp.norm_apply_le n i).trans_eq hn
  refine (norm_add_le _ _).trans ?_
  simpa [norm_mul, Complex.norm_real, norm_div] using (add_le_add hni hp).trans_eq (by norm_num : (1 : ℝ) + 1 = 2)

private theorem character_exp (z : Freq d) (x : Point d) :
    cellCharacter z x = Complex.exp (cellSymbol z x) := by
  change (∏ j, fourier (z j) (x j : UnitAddCircle)) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  simp only [cellSymbol, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    lattice, vec, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem profile_phase (n : Point d) (z : Freq d) (x : Point d × ℝ)
    (hx : 0 ≤ x.2) :
    profile (phase n z x) = cellCharacter z x.1 * Real.exp (-(rate n z * x.2)) := by
  have h : (phase n z x).re ≤ 1 / 2 := by
    rw [phase_re]
    have : 0 ≤ rate n z := by unfold rate; positivity
    linarith [mul_nonneg this hx]
  rw [profile, cutoff_one h, mul_one, phase_apply, character_exp, sub_eq_add_neg,
    Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private def assemble {I : Type*} [Fintype I] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Ls : I → X →L[ℝ] ℝ) : X →L[ℝ] Vec I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi Ls)

private theorem norm_vec_le_sum {I : Type*} [Fintype I] (x : Vec I) :
    ‖x‖ ≤ ∑ j, ‖x j‖ := by
  classical
  have hx := (EuclideanSpace.basisFun I ℝ).sum_repr x
  calc
    ‖x‖ = ‖∑ i, x i • EuclideanSpace.single i (1 : ℝ)‖ := by
      congr 1
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hx.symm
    _ ≤ _ := (norm_sum_le _ _).trans_eq <| by
      simp [norm_smul, EuclideanSpace.single, PiLp.norm_single]

private def rowMap (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  assemble fun β => PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (i, β)

private def output (n : Point d) (z : Freq d) (a : Fin m → ℂ) :
    ℂ →L[ℝ] Vec (Fin d × Fin m) :=
  assemble fun j => Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ)
    (a j.2 * amplitude n (project n (lattice z)) j.1))

private theorem output_apply (n : Point d) (z : Freq d) (a : Fin m → ℂ)
    (u : ℂ) (i : Fin d) (β : Fin m) :
    output n z a u (i, β) = (a β * amplitude n (project n (lattice z)) i * u).re := rfl

private theorem output_zero (n : Point d) (z : Freq d) (a : Fin m → ℂ)
    (ha : ∀ β, a β = 0) : output n z a = 0 := by
  ext u j
  obtain ⟨i, β⟩ := j
  simp [output_apply, ha]

private theorem output_norm_le (n : Point d) (hn : ‖n‖ = 1) (z : Freq d) (a : Fin m → ℂ) :
    ‖output n z a‖ ≤ (2 * d : ℝ) * ∑ β, ‖a β‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  refine (norm_vec_le_sum _).trans ?_
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : Fin d, ∑ β : Fin m, ‖a β‖ * 2 * ‖u‖ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun β _ => ?_
      rw [output_apply]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
      exact amplitude_bound _ _ hn _
    _ = _ := by
      simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private def component (β : Fin m) : Value m →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin m => ℝ) β)

private theorem component_smooth (h : Field d m) (hh : TorusSmooth h) (β : Fin m) :
    TorusSmooth (component β ∘ h) :=
  ⟨(component β).contDiff.comp hh.1, fun θ z => congrArg (component β) (hh.2 θ z)⟩

private theorem cell_word {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hu : ContDiff ℝ ∞ u) (w : List (Fin d)) (x : Point d) :
    cellDerivs w u x = iteratedFDeriv ℝ w.length u x (fun j => basis (w.get j)) := by
  induction w generalizing x with
  | nil => simp [cellDerivs, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    simp only [cellDerivs, List.length_cons, derivCoord]
    rw [funext ih]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length u) x :=
      (hu.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).differentiableAt
    rw [hd.iteratedFDeriv_succ_apply_left']
    rfl

private theorem component_jet {h : Field d m} (hh : TorusSmooth h) {k B}
    (hB : CellJetBound k B h) (β : Fin m) :
    CellJetBound k B (component β ∘ h) := by
  intro w hw x
  rw [cell_word (component_smooth h hh β).1, (component β).iteratedFDeriv_comp_left hh.1.contDiffAt (by simp)]
  change ‖((iteratedFDeriv ℝ w.length h x (fun j => basis (w.get j)) β : ℝ) : ℂ)‖ ≤ B
  rw [Complex.norm_real, ← cell_word hh.1]
  exact (PiLp.norm_apply_le _ β).trans (hB w hw x)

private theorem cellCoeff_component_zero {h : Field d m} (hh : CellUnknown h) (β : Fin m) :
    cellCoeff (component β ∘ h) 0 = 0 := by
  have hc (x : Point d) : cellCharacter (0 : Freq d) x = 1 := by
    rw [character_exp]
    have hz : lattice (0 : Freq d) = 0 := by ext i; exact Int.cast_zero
    simp [cellSymbol, hz]
  simp only [cellCoeff, neg_zero, hc, one_mul, average]
  change (∫ x, component β (h x) ∂torus d) = 0
  rw [(component β).integral_comp_comm hh.2.1]
  change component β (average h) = 0
  rw [hh.2.2, map_zero]

private theorem stack_word {F : Point d × ℝ → Vec (Fin d × Fin m)} (hF : ContDiff ℝ ∞ F)
    (w : List (Fin d)) (x : Point d × ℝ) :
    liftStack (fun i z => cellDerivs w (fun θ => rowMap i (F (θ, z.2))) z.1) x =
      iteratedFDeriv ℝ w.length F x (fun j => (basis (w.get j), 0)) := by
  let L := ContinuousLinearMap.inl ℝ (Point d) ℝ
  let f := fun y : Point d × ℝ => F (y + (0, x.2))
  have hf : ContDiff ℝ ∞ f := hF.comp (contDiff_id.add contDiff_const)
  ext j
  obtain ⟨i, β⟩ := j
  change cellDerivs w (fun θ => rowMap i (F (θ, x.2))) x.1 β = _
  rw [show (fun θ => rowMap i (F (θ, x.2))) = rowMap i ∘ f ∘ L by
    funext θ
    change rowMap i (F (θ, x.2)) = rowMap i (F ((θ, 0) + (0, x.2)))
    simp]
  rw [cell_word ((rowMap i).contDiff.comp (hf.comp L.contDiff)),
    (rowMap i).iteratedFDeriv_comp_left (hf.comp L.contDiff).contDiffAt (by simp),
    L.iteratedFDeriv_comp_right hf x.1 (by simp)]
  change (iteratedFDeriv ℝ w.length f (x.1, 0) (fun j => (basis (w.get j), 0))) (i, β) = _
  rw [iteratedFDeriv_comp_add_right]
  simp

private def coeffWeight (a : (Freq d) → Fin m → ℂ) (r : ℕ) (z : Freq d) : ℝ :=
  ∑ β, cellWeight z ^ r * ‖a z β‖

private theorem coeffWeight_nonneg (a : (Freq d) → Fin m → ℂ) (r : ℕ) (z : Freq d) :
    0 ≤ coeffWeight a r z := by
  unfold coeffWeight cellWeight
  exact Finset.sum_nonneg fun _ _ => by positivity

private def energyFactor (d : ℕ) (s : ℝ) (r : ℕ) : ℝ :=
  (2 * d : ℝ) * (4 * Real.pi) ^ r * Real.Gamma s ^ (1 / 2 : ℝ)

private theorem energyFactor_nonneg (d : ℕ) {s : ℝ} (hs : 0 < s) (r : ℕ) :
    0 ≤ energyFactor d s r := by unfold energyFactor; positivity

private theorem mode_majorant (n : Point d) (hn : ‖n‖ = 1) (a : (Freq d) → Fin m → ℂ)
    (r : ℕ) (z : Freq d) :
    ‖output n z (a z)‖ * ‖phase n z‖ ^ r ≤
      ((2 * d : ℝ) * (4 * Real.pi) ^ r) * coeffWeight a r z := by
  calc
    _ ≤ ((2 * d : ℝ) * ∑ β, ‖a z β‖) * ((4 * Real.pi) * cellWeight z) ^ r := by
      gcongr
      · exact output_norm_le _ hn _ _
      · exact phase_norm_le _ hn _
    _ = _ := by rw [coeffWeight, ← Finset.mul_sum, mul_pow]; ring

private theorem mode_energy
    (n : Point d) (hn : ‖n‖ = 1) {κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ z : Freq d, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    (a : (Freq d) → Fin m → ℂ) (ha0 : ∀ β, a 0 β = 0)
    (hcell : torus d univ = 1) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (r : ℕ) (z : Freq d) :
    eLpNorm (iteratedFDeriv ℝ r (mode (output n z (a z)) (phase n z))) 2
      (liftPowerMeasure d (s - 1)) ≤
      ENNReal.ofReal (energyFactor d s r * κ ^ (-s / 2) * coeffWeight a (r + 1) z) := by
  let u := mode (output n z (a z)) (phase n z)
  have hc := (mode_smooth (output n z (a z)) (phase n z)).continuous_iteratedFDeriv (m := r) (by simp)
  change eLpNorm (iteratedFDeriv ℝ r u) 2 _ ≤ _
  by_cases hz : z = 0
  · have he : u = (fun _ => 0) := by
      subst z
      dsimp only [u]
      rw [output_zero _ _ _ ha0]
      rfl
    have hzero (x : Point d × ℝ) : ‖iteratedFDeriv ℝ r u x‖ ≤ (0 : ℝ) := by
      rw [he, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    have hle := eLpNorm_mono_ae_real (p := 2) (μ := liftPowerMeasure d (s - 1))
      hc.aestronglyMeasurable (ae_of_all _ hzero)
    exact hle.trans (by rw [eLpNorm_fun_zero]; exact bot_le)
  have hr := rate_pos n hκ hd hz
  refine (eLpNorm_exp_bound (M := ‖output n z (a z)‖ * ‖phase n z‖ ^ r) hc hcell hs hr
    (by positivity) (fun x hx => ?_)).trans ?_
  · rw [← phase_re]
    exact mode_deriv_decay (output n z (a z)) (phase n z) r x (by rw [phase_re]; linarith [mul_pos hr hx])
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (((2 * d : ℝ) * (4 * Real.pi) ^ r) * coeffWeight a r z) *
          (Real.Gamma s ^ (1 / 2 : ℝ) * κ ^ (-s / 2) * cellWeight z) := by
        exact mul_le_mul (mode_majorant n hn a r z) (rate_moment n hκ hs hs₁ hd hz)
          (by positivity) (mul_nonneg (by positivity) (coeffWeight_nonneg a r z))
      _ = _ := by
        have he : coeffWeight a (r + 1) z = cellWeight z * coeffWeight a r z := by
          simp only [coeffWeight, pow_succ, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro β _
          ring
        rw [he]
        unfold energyFactor
        ring

private theorem series_energy
    (n : Point d) (hn : ‖n‖ = 1) {κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ z : Freq d, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    (a : (Freq d) → Fin m → ℂ) (ha0 : ∀ β, a 0 β = 0)
    (hcell : torus d univ = 1) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (r : ℕ) (ha : Summable (coeffWeight a (r + 1)))
    {F : Point d × ℝ → Vec (Fin d × Fin m)} (hF : ContDiff ℝ ∞ F)
    (hSum : ∀ x, HasSum (fun z => iteratedFDeriv ℝ r (mode (output n z (a z)) (phase n z)) x)
      (iteratedFDeriv ℝ r F x)) :
    eLpNorm (iteratedFDeriv ℝ r F) 2 (liftPowerMeasure d (s - 1)) ≤
      ENNReal.ofReal (energyFactor d s r * κ ^ (-s / 2) * (∑' z, coeffWeight a (r + 1) z)) := by
  let K := energyFactor d s r * κ ^ (-s / 2)
  have hK : 0 ≤ K := mul_nonneg (energyFactor_nonneg d hs r) (by positivity)
  rw [← tsum_mul_left]
  exact eLpNorm_series
    (fun z => ((mode_smooth (output n z (a z)) (phase n z)).continuous_iteratedFDeriv
      (m := r) (by simp)).aestronglyMeasurable)
    ((hF.continuous_iteratedFDeriv (m := r) (by simp)).aestronglyMeasurable) hSum (ha.mul_left K)
    (fun z => mul_nonneg hK (coeffWeight_nonneg a _ z)) (mode_energy n hn hκ hd a ha0 hcell hs hs₁ r)

private def coord (i : Fin d) (β : Fin m) : Vec (Fin d × Fin m) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (i, β)

private def traceCLM (n : Point d) (β : Fin m) : Vec (Fin d × Fin m) →L[ℝ] ℝ :=
  ∑ i, n i • coord i β

private def divCLM (n : Point d) (β : Fin m) :
    (Point d × ℝ →L[ℝ] Vec (Fin d × Fin m)) →L[ℝ] ℝ :=
  ∑ i, (coord i β).comp (ContinuousLinearMap.apply ℝ _ (project n (basis i), -n i))

private theorem normal_mode (n : Point d) (hn : ‖n‖ = 1) (z : Freq d) (a : Fin m → ℂ)
    (β : Fin m) (θ : Point d) :
    traceCLM n β (mode (output n z a) (phase n z) (θ, 0)) = (a β * cellCharacter z θ).re := by
  simp only [traceCLM, sum_apply, smul_apply, smul_eq_mul]
  calc
    _ = ∑ i, ((a β * cellCharacter z θ) * ((n i : ℂ) * amplitude n (project n (lattice z)) i)).re := by
      apply Finset.sum_congr rfl
      intro i _
      change n i * output n z a (profile (phase n z (θ, 0))) (i, β) = _
      rw [output_apply, profile_phase _ _ _ le_rfl]
      simp only [mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
      rw [show a β * cellCharacter z θ * ((n i : ℂ) * amplitude n (project n (lattice z)) i) =
        (n i : ℂ) * (a β * amplitude n (project n (lattice z)) i * cellCharacter z θ) by ring]
      simp [Complex.mul_re]
    _ = _ := by rw [← Complex.re_sum, ← Finset.mul_sum, amplitude_normal n _ hn (project_inner _ _ hn), mul_one]

private theorem div_mode (n : Point d) (hn : ‖n‖ = 1) (z : Freq d) (a : Fin m → ℂ)
    (β : Fin m) (x : Point d × ℝ) (hx : 0 < x.2)
    (hp : ‖project n (lattice z)‖ ≠ 0 ∨ ∀ β, a β = 0) :
    divCLM n β (fderiv ℝ (mode (output n z a) (phase n z)) x) = 0 := by
  rcases hp with hp | ha
  · have ht : (phase n z x).re < 1 / 2 := by
      rw [phase_re]
      have hr : 0 ≤ rate n z := by unfold rate; positivity
      linarith [mul_nonneg hr hx.le]
    simp only [divCLM, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
    calc
      _ = ∑ i, ((a β * Complex.exp (phase n z x)) *
          (amplitude n (project n (lattice z)) i * phase n z (project n (basis i), -n i))).re := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mode_deriv_exp _ _ ht]
        change output n z a _ (i, β) = _
        rw [output_apply]
        congr 1
        ring
      _ = 0 := by rw [← Complex.re_sum, ← Finset.mul_sum, amplitude_div n hn z hp, mul_zero, Complex.zero_re]
  · rw [output_zero _ _ _ ha]
    have hzero : mode (0 : ℂ →L[ℝ] Vec (Fin d × Fin m)) (phase n z) = fun _ => 0 := rfl
    simp [hzero]

private theorem rows_div {F : Point d × ℝ → Vec (Fin d × Fin m)}
    {x : Point d × ℝ} (hF : DifferentiableAt ℝ F x) (n : Point d) (β : Fin m) :
    (∑ i, liftDeriv n i (rowMap i ∘ F) x) β = divCLM n β (fderiv ℝ F x) := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) β
  change P (∑ i, liftDeriv n i (rowMap i ∘ F) x) = _
  rw [map_sum]
  simp only [liftDeriv, divCLM, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_comp x (rowMap i).differentiableAt hF, ContinuousLinearMap.fderiv]
  rfl

private theorem rows_trace (n : Point d) (u : Vec (Fin d × Fin m)) (β : Fin m) :
    (∑ i, n i • rowMap i u) β = traceCLM n β u := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) β
  change P (∑ i, n i • rowMap i u) = _
  rw [map_sum]
  simp only [traceCLM, sum_apply, smul_apply, map_smul]
  rfl

private theorem jet_norm_le {F : Point d × ℝ → Vec (Fin d × Fin m)}
    (hF : ContDiff ℝ ∞ F) (w : List (Fin d)) (x : Point d × ℝ) :
    ‖liftStack (fun i z => cellDerivs w (fun θ => rowMap i (F (θ, z.2))) z.1) x‖ ≤
      ‖iteratedFDeriv ℝ w.length F x‖ := by
  rw [stack_word hF]
  exact (ContinuousMultilinearMap.le_opNorm_mul_pow_of_le (b := 1) _ (by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    change max ‖basis (w.get j)‖ ‖(0 : ℝ)‖ ≤ 1
    simp [basis, EuclideanSpace.single, PiLp.norm_single])).trans_eq (by simp)

end CylinderFourier

open CylinderFourier

/-- PROOF §7.5. Smooth solenoidal Fourier lifting for the weighted Neumann estimate
in place of the general-conormal strip estimate cited at SZ17 L1629–1650. -/
theorem TorusCylinderFlux.proof : TorusCylinderFlux.Stmt := by
  classical
  intro d m σ hσ hσ₁
  choose D hD hcoef using TorusFourierDecay.proof d
  let C := fun r => (energyFactor d σ r * m + 1) * D (r + 1)
  refine ⟨C, fun r => mul_pos (by have := energyFactor_nonneg d hσ r; positivity) (hD _), ?_⟩
  intro n κ hn hκ hd h hh
  let a := fun (z : Fin d → ℤ) (β : Fin m) => cellCoeff (component β ∘ h) z
  have ha0 (β : Fin m) : a 0 β = 0 := cellCoeff_component_zero hh β
  have hSmooth (β : Fin m) := component_smooth h hh.1 β
  have hSumCoef (r : ℕ) (β : Fin m) :
      Summable (fun z => cellWeight z ^ r * ‖a z β‖) := by
    obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d h hh.1).2 (r + d + 2)
    exact (hcoef r _ B (hSmooth β) (component_jet hh.1 hB β)).1
  have ha (r : ℕ) : Summable (coeffWeight a r) := by
    have hs (S : Finset (Fin m)) : Summable (fun z => ∑ β ∈ S, cellWeight z ^ r * ‖a z β‖) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert β S hβ ih =>
        simp only [Finset.sum_insert hβ]
        exact (hSumCoef r β).add ih
    exact hs Finset.univ
  let A := fun z => output n z (a z)
  let F := fun x => ∑' z, mode (A z) (phase n z) x
  obtain ⟨hF, hMode, hDiff, hDeriv⟩ := mode_series A (phase n) (fun r =>
    Summable.of_nonneg_of_le (fun _ => by positivity) (mode_majorant n hn a r)
      ((ha r).mul_left ((2 * d : ℝ) * (4 * Real.pi) ^ r)))
  have hcell := (TorusQuotientMeasure.proof d).2
  have hEnergy (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (r : ℕ) :=
    series_energy n hn hκ hd a ha0 hcell hs hs₁ r (ha (r + 1)) hF (hDeriv r)
  let G := fun i => rowMap i ∘ F
  have hG (i : Fin d) : ContDiff ℝ ∞ (G i) := (rowMap i).contDiff.comp hF
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨⟨univ, isOpen_univ, subset_univ _, (hG i).contDiffOn⟩, ?_, ?_⟩
    · intro t ht θ z
      have hPer (w : Fin d → ℤ) :
          mode (A w) (phase n w) (θ + lattice z, t) = mode (A w) (phase n w) (θ, t) := by
        simp only [mode, Function.comp_apply, profile_phase n w (θ + lattice z, t) ht, profile_phase n w (θ, t) ht,
          (TorusCharacterCalc.proof d w).1.2 θ z]
      exact congrArg (rowMap i) (tsum_congr hPer)
    · intro r
      have hM : MemLp (iteratedFDeriv ℝ r F) 2 (cylinderMeasure d) := by
        rw [memLp_iff]
        have hmeasure : liftPowerMeasure d (1 - 1) = cylinderMeasure d := by
          simp [liftPowerMeasure]
        rw [← hmeasure]
        exact (hEnergy 1 one_pos le_rfl r).trans_lt ENNReal.ofReal_lt_top
      refine (hM.const_smul ‖rowMap (m := m) i‖).mono
        ((hG i).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [(rowMap i).iteratedFDeriv_comp_left hF.contDiffAt (by simp), Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  · intro θ t ht
    ext β
    change (∑ i, liftDeriv n i (rowMap i ∘ F) (θ, t)) β = 0
    rw [rows_div (hF.differentiable (by simp) (θ, t))]
    have hm (z : Fin d → ℤ) :
        divCLM n β (fderiv ℝ (mode (A z) (phase n z)) (θ, t)) = 0 := by
      apply div_mode n hn z (a z) β (θ, t) ht
      rcases eq_or_ne z 0 with rfl | hz
      · exact Or.inr ha0
      · exact Or.inl (norm_ne_zero_iff.mpr (by
          have h := rate_pos n hκ hd hz
          intro he
          simp [rate, he] at h))
    have H := (divCLM n β).hasSum (hDiff (θ, t))
    simp only [hm] at H
    exact H.unique (by simp)
  · intro θ
    ext β
    change (∑ i, n i • rowMap i (F (θ, 0))) β = _
    rw [rows_trace]
    have hTrace := (traceCLM n β).hasSum (hMode (θ, 0))
    change HasSum (fun z => traceCLM n β (mode (output n z (a z)) (phase n z) (θ, 0))) _ at hTrace
    simp only [normal_mode n hn] at hTrace
    have hI := Complex.reCLM.hasSum (TorusFourierInversion.proof d _ (hSmooth β) θ)
    change HasSum (fun z => (a z β * cellCharacter z θ).re) (h θ β) at hI
    exact hTrace.unique hI
  · intro w B hB
    let r := w.length
    let J := liftStack (fun i z => cellDerivs w (fun θ => G i (θ, z.2)) z.1)
    let ν := liftPowerMeasure d (σ - 1)
    have hJ : Continuous J := by
      have hEq : J = fun x => iteratedFDeriv ℝ r F x (fun j => (basis (w.get j), 0)) :=
        funext (stack_word hF w)
      rw [hEq]
      exact (continuous_eval_const _).comp (hF.continuous_iteratedFDeriv (by simp))
    have htsum : ∑' z, coeffWeight a (r + 1) z ≤ m * (D (r + 1) * B) := by
      unfold coeffWeight
      rw [Summable.tsum_finsetSum (fun β _ => hSumCoef (r + 1) β)]
      calc
        _ ≤ ∑ _β : Fin m, D (r + 1) * B := by
          refine Finset.sum_le_sum fun β _ => ?_
          have hk : r + 1 + d + 2 = w.length + d + 3 := by dsimp [r]; omega
          have hB' : CellJetBound (r + 1 + d + 2) B h := hk ▸ hB
          exact (hcoef (r + 1) _ B (hSmooth β) (component_jet hh.1 hB' β)).2
        _ = _ := by simp
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) 0)
    have hNorm : eLpNorm J 2 ν ≤ ENNReal.ofReal (C r * κ ^ (-σ / 2) * B) := by
      refine (eLpNorm_mono_ae hJ.aestronglyMeasurable (ae_of_all _ (jet_norm_le hF w))).trans
        ((hEnergy σ hσ hσ₁.le r).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have hK := energyFactor_nonneg d hσ r
      calc
        _ ≤ energyFactor d σ r * κ ^ (-σ / 2) * (m * (D (r + 1) * B)) :=
          mul_le_mul_of_nonneg_left htsum (by positivity)
        _ = (energyFactor d σ r * m) * (D (r + 1) * κ ^ (-σ / 2) * B) := by ring
        _ ≤ (energyFactor d σ r * m + 1) * (D (r + 1) * κ ^ (-σ / 2) * B) := by
          have := hD (r + 1)
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = _ := by dsimp [C]; ring
    have he : exponent 2 = 2 := by norm_num [exponent]
    have hC₀ : 0 ≤ C r * κ ^ (-σ / 2) * B := by
      have := energyFactor_nonneg d hσ r
      dsimp only [C]
      have := hD (r + 1)
      positivity
    change LpBound 2 ν J _
    rw [LpBound, normLp, he, memLp_iff, lpNorm]
    exact ⟨hNorm.trans_lt ENNReal.ofReal_lt_top,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq (ENNReal.toReal_ofReal hC₀)⟩

end BoundaryLayers
