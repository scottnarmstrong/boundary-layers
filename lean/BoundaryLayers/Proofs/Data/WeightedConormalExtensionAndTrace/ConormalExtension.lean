/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import BoundaryLayers.Statements.Data.Comparison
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
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import Mathlib.Algebra.Order.Chebyshev
/-! PROOF §7.5 and SZ17 L1629–1650. The flux uses a frequency-scaled cutoff at negative depth. The
quadratic estimate uses Parseval to require only two derivatives of the face datum. The cutoff and
mode construction are those of `BoundaryLayers/Proofs/Cell/CylinderFlux/FourierExtension.lean`. -/
open MeasureTheory Set Filter Complex
open scoped BigOperators ContDiff ENNReal Topology RealInnerProductSpace
noncomputable section
namespace BoundaryLayers
namespace DataConormalFourier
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
private theorem depth_ae (d : ℕ) : ∀ᵐ x ∂cylinderMeasure d, 0 < x.2 := by
  rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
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
private def coeffWeight (a : (Freq d) → Fin m → ℂ) (r : ℕ) (z : Freq d) : ℝ :=
  ∑ β, cellWeight z ^ r * ‖a z β‖
private theorem mode_majorant (n : Point d) (hn : ‖n‖ = 1) (a : (Freq d) → Fin m → ℂ) (r : ℕ) (z : Freq d) :
    ‖output n z (a z)‖ * ‖phase n z‖ ^ r ≤
      ((2 * d : ℝ) * (4 * Real.pi) ^ r) * coeffWeight a r z := by
  calc
    _ ≤ ((2 * d : ℝ) * ∑ β, ‖a z β‖) * ((4 * Real.pi) * cellWeight z) ^ r := by
      gcongr
      · exact output_norm_le _ hn _ _
      · exact phase_norm_le _ hn _
    _ = _ := by rw [coeffWeight, ← Finset.mul_sum, mul_pow]; ring
private theorem unweighted_exp_norm (n : Point d) (z : Freq d) (hρ : 0 < rate n z) :
    eLpNorm (fun x : Point d × ℝ => Real.exp (-(rate n z * x.2))) 2 (cylinderMeasure d) =
      ENNReal.ofReal (((1 / (2 * rate n z)) ^ (1 : ℝ) * Real.Gamma 1) ^ (1 / 2 : ℝ)) := by
  let f := fun x : Point d × ℝ => Real.exp (-(rate n z * x.2))
  have hf : Continuous f := by dsimp [f]; fun_prop
  change eLpNorm f 2 _ = _
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_enorm, cylinderMeasure, lintegral_prod _ (by fun_prop)]
  norm_num only [ENNReal.toReal_ofNat]
  have he (θ : Point d) : (∫⁻ t in Ioi (0 : ℝ), ‖f (θ, t)‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal ((1 / (2 * rate n z)) ^ (1 : ℝ) * Real.Gamma 1) := by
    rw [← lintegral_gamma one_pos (by positivity : 0 < 2 * rate n z)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    simp only [sub_self, Real.rpow_zero, one_mul, f, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (Real.exp_nonneg _), ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_mul]
    congr 2
    ring
  simp only [he, lintegral_const, (TorusQuotientMeasure.proof d).2, mul_one]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
private theorem mode_energy (n : Point d) {κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ z : Freq d, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    (a : (Freq d) → Fin m → ℂ) (ha0 : ∀ β, a 0 β = 0) (r : ℕ) (z : Freq d) :
    eLpNorm (iteratedFDeriv ℝ r (mode (output n z (a z)) (phase n z))) 2
      (cylinderMeasure d) ≤ ENNReal.ofReal
      ((‖output n z (a z)‖ * ‖phase n z‖ ^ r) * (κ ^ (-(1 : ℝ) / 2) * cellWeight z)) := by
  let u := mode (output n z (a z)) (phase n z)
  change eLpNorm (iteratedFDeriv ℝ r u) 2 _ ≤ _
  have hu : Continuous (iteratedFDeriv ℝ r u) :=
    (mode_smooth (output n z (a z)) (phase n z)).continuous_iteratedFDeriv (by simp)
  by_cases hz : z = 0
  · have hf : u = fun _ => 0 := by
      subst z
      dsimp only [u]
      rw [output_zero _ _ _ ha0]
      rfl
    have hzero (x : Point d × ℝ) : ‖iteratedFDeriv ℝ r u x‖ ≤ (0 : ℝ) := by
      rw [hf, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    have hle := eLpNorm_mono_ae_real (p := 2) (μ := cylinderMeasure d)
      hu.aestronglyMeasurable (ae_of_all _ hzero)
    exact hle.trans (by rw [eLpNorm_fun_zero]; exact bot_le)
  let f := fun x : Point d × ℝ => Real.exp (-(rate n z * x.2))
  let M := ‖output n z (a z)‖ * ‖phase n z‖ ^ r
  have hm : 0 ≤ M := by positivity
  have hρ := rate_pos n hκ hd hz
  have hpoint : ∀ᵐ x ∂cylinderMeasure d, ‖iteratedFDeriv ℝ r u x‖ ≤ M * f x := by
    filter_upwards [depth_ae d] with x hx
    dsimp only [f]
    rw [← phase_re]
    exact mode_deriv_decay _ _ _ _ (by rw [phase_re]; linarith [mul_pos hρ hx])
  refine (eLpNorm_mono_ae_real hu.aestronglyMeasurable hpoint).trans ?_
  change eLpNorm (M • f) 2 (cylinderMeasure d) ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hm, ENNReal.ofReal_mul hm]
  refine mul_le_mul_right ?_ _
  rw [unweighted_exp_norm n z hρ]
  apply ENNReal.ofReal_le_ofReal
  simpa using rate_moment n hκ one_pos le_rfl hd hz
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
private theorem cell_weight_four (z : Freq d) :
    cellWeight z ^ 4 ≤ 8 * (1 + d * ∑ i : Fin d, ‖cellSymbol z (basis i)‖ ^ 4) := by
  have hcoord (i : Fin d) : ‖lattice z i‖ ≤ ‖cellSymbol z (basis i)‖ := by
    have hinner : inner ℝ (lattice z) (basis i) = lattice z i := by
      simp [basis, EuclideanSpace.inner_single_right]
    rw [cellSymbol, hinner, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith [Real.pi_gt_three])
  have hsum : ‖lattice z‖ ^ 4 ≤ d * ∑ i : Fin d, ‖cellSymbol z (basis i)‖ ^ 4 := by
    calc
      ‖lattice z‖ ^ 4 = (∑ i : Fin d, (lattice z i) ^ 2) ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq]; ring
      _ ≤ d * ∑ i : Fin d, ((lattice z i) ^ 2) ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin d => (lattice z i) ^ 2))
      _ ≤ _ := by
        gcongr with i
        calc
          _ = |lattice z i| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
          _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (by simpa using hcoord i) 4
  have h₁ : cellWeight z ^ 2 ≤ 2 * (1 + ‖lattice z‖ ^ 2) := by
    unfold cellWeight
    nlinarith [sq_nonneg (‖lattice z‖ - 1)]
  have h₂ : (1 + ‖lattice z‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖lattice z‖ ^ 4) := by
    nlinarith [sq_nonneg (‖lattice z‖ ^ 2 - 1)]
  calc
    _ = (cellWeight z ^ 2) ^ 2 := by ring
    _ ≤ (2 * (1 + ‖lattice z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ _ := by rw [mul_pow]; linarith
private theorem jet_parseval {u : Point d → ℂ} (hu : TorusSmooth u) {B : ℝ}
    (hB : CellJetBound 2 B u) :
    (∑' z : Freq d, ENNReal.ofReal (cellWeight z ^ 4 * ‖cellCoeff u z‖ ^ 2))
      ≤ ENNReal.ofReal (8 * (1 + (d : ℝ) ^ 2) * B ^ 2) := by
  classical
  have hmass := (TorusQuotientMeasure.proof d).2
  let : IsFiniteMeasure (torus d) := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  let w : Option (Fin d) → List (Fin d) := fun j => j.elim [] fun i => [i, i]
  let a := fun j z => ‖cellCoeff (cellDerivs (w j) u) z‖ ^ 2
  have hP (j) := (TorusParseval.proof d _ ((TorusSmoothData.proof d u hu).1 (w j)).1).2
  have hsum (j) : (∑' z, ENNReal.ofReal (a j z)) ≤ ENNReal.ofReal (B ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hP j).summable, (hP j).tsum_eq]
    apply ENNReal.ofReal_le_ofReal
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (B ^ 2)) (ae_of_all _ fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (hB (w j) (by cases j <;> simp [w]) x) 2)).trans_eq ?_
    simp [Measure.real, hmass]
  have hcoeff (i : Fin d) (z : Freq d) :
      a (some i) z = ‖cellSymbol z (basis i)‖ ^ 4 * ‖cellCoeff u z‖ ^ 2 := by
    have hsv : TorusSmooth (derivCoord i u) := ((TorusSmoothData.proof d u hu).1 [i]).1
    change ‖cellCoeff (fun x => fderiv ℝ (derivCoord i u) x (basis i)) z‖ ^ 2 = _
    rw [TorusFourierDerivative.proof d _ hsv]
    change ‖cellSymbol z (basis i) * cellCoeff (fun x => fderiv ℝ u x (basis i)) z‖ ^ 2 = _
    rw [TorusFourierDerivative.proof d _ hu]
    rw [norm_mul, norm_mul]
    ring
  calc
    _ ≤ ∑' z, ENNReal.ofReal 8 * (ENNReal.ofReal (a none z) +
        ENNReal.ofReal d * ∑ i : Fin d, ENNReal.ofReal (a (some i) z)) := by
      apply ENNReal.tsum_le_tsum
      intro z
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ d),
        ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ 8 * (a none z + d * ∑ i : Fin d, a (some i) z)
      simp only [hcoeff, ← Finset.sum_mul]
      change _ ≤ 8 * (‖cellCoeff u z‖ ^ 2 + _)
      convert mul_le_mul_of_nonneg_right (cell_weight_four z) (sq_nonneg ‖cellCoeff u z‖) using 1
      ring
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      calc
        _ ≤ ENNReal.ofReal 8 * (ENNReal.ofReal (B ^ 2) +
            ENNReal.ofReal d * ∑ _i : Fin d, ENNReal.ofReal (B ^ 2)) := by
          gcongr
          exacts [hsum none, hsum (some _)]
        _ = _ := by
          simp only [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg B),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ d),
            ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
          congr 1
          ring
private theorem slice_energy {b : (Freq d) → ℂ} (hb : ∀ k, Summable
    (fun z => cellWeight z ^ k * ‖b z‖)) {f : Point d → ℝ}
    (hf : ∀ θ, HasSum (fun z => (b z * cellCharacter z θ).re) (f θ)) :
    (∫⁻ θ, ‖f θ‖ₑ ^ (2 : ℝ) ∂torus d) ≤ ∑' z, ENNReal.ofReal (‖b z‖ ^ 2) := by
  let u : Point d → ℂ := fun θ => ∑' z, b z * cellCharacter z θ
  obtain ⟨hu, hc, _⟩ := TorusFourierSynthesis.proof d b hb
  rcases TorusParseval.proof d u hu with ⟨hi, hsum⟩
  change ∀ z, cellCoeff u z = b z at hc
  simp only [hc] at hsum
  have hpoint (θ : Point d) : f θ = (u θ).re := by
    rw [show (u θ).re = ∑' z, (b z * cellCharacter z θ).re from
      Complex.reCLM.map_tsum (Summable.of_norm_bounded (hb 0) (fun z => by
        simp [(TorusCharacterCalc.proof d z).2.1]))]
    exact (hf θ).tsum_eq.symm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable, hsum.tsum_eq,
    average, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  apply lintegral_mono
  intro θ
  change ‖f θ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (‖u θ‖ ^ 2)
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, hpoint]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
private theorem scalar_energy (n : Point d) {κ s B K : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hs₁ : s ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hd : ∀ z : Freq d, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖)
    {u : Point d → ℂ} (hu : TorusSmooth u) (hj : CellJetBound 2 B u)
    (a : (Freq d) → ℂ) (ha0 : a 0 = 0)
    (ha : ∀ z, ‖a z‖ ≤ K * cellWeight z * ‖cellCoeff u z‖)
    (hdec : ∀ k, Summable (fun z => cellWeight z ^ k * ‖a z‖))
    {f : Point d × ℝ → ℝ} (hf : Continuous f)
    (hfSum : ∀ θ t, 0 < t → HasSum
      (fun z => ((a z * Real.exp (-(rate n z * t))) * cellCharacter z θ).re) (f (θ, t))) :
    eLpNorm f 2 (liftPowerMeasure d (s - 1)) ≤
      ENNReal.ofReal (K * Real.sqrt (Real.Gamma s * (8 * (1 + (d : ℝ) ^ 2))) *
        κ ^ (-s / 2) * B) := by
  let : IsFiniteMeasure (torus d) := ⟨((TorusQuotientMeasure.proof d).2).trans_lt ENNReal.one_lt_top⟩
  let v := κ ^ (-s / 2)
  let U := 8 * (1 + (d : ℝ) ^ 2)
  let Q := K * Real.sqrt (Real.Gamma s * U) * v * B
  have hQ : 0 ≤ Q := by positivity
  have hΓ : 0 ≤ Real.Gamma s := Real.Gamma_nonneg_of_nonneg hs.le
  have hfMeas : Measurable (fun x => ‖f x‖ₑ ^ (2 : ℝ)) := hf.measurable.enorm.pow_const _
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_enorm]
  norm_num only [ENNReal.toReal_ofNat]
  suffices h : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂liftPowerMeasure d (s - 1)) ≤ ENNReal.ofReal (Q ^ 2) by
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two,
      ← Real.rpow_mul hQ]
    rw [show (2 * (1 / 2) : ℝ) = 1 by norm_num, Real.rpow_one]
  let b := fun (t : ℝ) (z : Freq d) => a z * (Real.exp (-(rate n z * t)) : ℂ)
  have hr₀ (z : Freq d) : 0 ≤ rate n z := by unfold rate; positivity
  have hslice (t : ℝ) (ht : 0 < t) := slice_energy (b := b t) (fun k =>
    Summable.of_nonneg_of_le (fun _ => by unfold cellWeight; positivity) (fun z => by
      simp only [b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hr₀ z) ht.le))
      calc
        _ = cellWeight z ^ k * ‖a z‖ * Real.exp (-(rate n z * t)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by unfold cellWeight; positivity) he)
      (hdec k)) (fun θ => hfSum θ t ht)
  rw [liftPowerMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfMeas,
    cylinderMeasure, lintegral_prod_symm' _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∑' z, ENNReal.ofReal (t ^ (s - 1) * ‖b t z‖ ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change 0 < t at ht
      simp only [Pi.mul_apply]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (show _ ≤ _ * _ from mul_le_mul_right (hslice t ht) _).trans_eq ?_
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    _ = ∑' z, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * ‖b t z‖ ^ 2) := by
      exact lintegral_tsum (fun z => (show Measurable (fun t : ℝ =>
        ENNReal.ofReal (t ^ (s - 1) * ‖b t z‖ ^ 2)) by dsimp [b]; fun_prop).aemeasurable)
    _ ≤ ∑' z, ENNReal.ofReal ((K ^ 2 * Real.Gamma s * v ^ 2) *
        (cellWeight z ^ 4 * ‖cellCoeff u z‖ ^ 2)) := by
      apply ENNReal.tsum_le_tsum
      intro z
      by_cases hz : z = 0
      · simp [hz, b, ha0]
      have hr := rate_pos n hκ hd hz
      have hfactor (t : ℝ) (ht : 0 < t) :
          ENNReal.ofReal (t ^ (s - 1) * ‖b t z‖ ^ 2) =
            ENNReal.ofReal (‖a z‖ ^ 2) *
              ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((2 * rate n z) * t))) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        dsimp [b]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
          ← Real.exp_nat_mul]
        ring_nf
      rw [lintegral_congr_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hfactor),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gamma hs (by positivity : 0 < 2 * rate n z),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (rate_moment n hκ hs hs₁ hd hz) 2
      rw [← Real.rpow_mul_natCast (by positivity), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
        Real.rpow_one, mul_pow, mul_pow, ← Real.rpow_mul_natCast hΓ,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h
      calc
        _ ≤ (K * cellWeight z * ‖cellCoeff u z‖) ^ 2 *
            (Real.Gamma s * v ^ 2 * cellWeight z ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ha z) 2) h (by positivity) (sq_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K ^ 2 * Real.Gamma s * v ^ 2)]
      rw [ENNReal.tsum_mul_left]
      refine (show _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _ from
        mul_le_mul_right (jet_parseval hu hj) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [Q]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
end DataConormalFourier
open DataConormalFourier
/-- Weighted solenoidal extension, replacing the strip estimate in SZ17 L1629–1650. -/
public theorem DataConormalExtension.proof : DataConormalExtension.Stmt := by
  classical
  intro d m s hs hs₁
  choose D _hD hcoef using TorusFourierDecay.proof d
  let K := 8 * Real.pi + 2
  let L := K * Real.sqrt (Real.Gamma s * (8 * (1 + (d : ℝ) ^ 2)))
  refine ⟨1 + (d : ℝ) * m * L, by dsimp [L, K]; positivity, ?_⟩
  intro n κ B hn hκ _hκ₁ hB₀ hd h hh hB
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
  have hEnergy (r : ℕ) : MemLp (iteratedFDeriv ℝ r F) 2 (cylinderMeasure d) := by
    let b := fun z => (‖A z‖ * ‖phase n z‖ ^ r) * (κ ^ (-(1 : ℝ) / 2) * cellWeight z)
    have hb : Summable b := by
      refine Summable.of_nonneg_of_le (fun z => by dsimp [b]; unfold cellWeight; positivity) ?_
        ((ha (r + 1)).mul_left (((2 * d : ℝ) * (4 * Real.pi) ^ r) * κ ^ (-(1 : ℝ) / 2)))
      intro z
      dsimp only [b, A]
      apply (mul_le_mul_of_nonneg_right (mode_majorant n hn a r z) (by unfold cellWeight; positivity)).trans_eq
      simp only [coeffWeight, pow_succ, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro β _
      ring
    have hcontinuous (z : Fin d → ℤ) := (mode_smooth (A z) (phase n z)).continuous_iteratedFDeriv
      (m := r) (by simp)
    have hmeas := (hF.continuous_iteratedFDeriv (m := r) (by simp)).aestronglyMeasurable
      (μ := cylinderMeasure d)
    have hbound := eLpNorm_series (fun z => (hcontinuous z).aestronglyMeasurable)
      hmeas (hDeriv r) hb (fun z => by dsimp [b]; unfold cellWeight; positivity)
      (mode_energy n hκ hd a ha0 r)
    exact hbound.trans_lt ENNReal.ofReal_lt_top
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
      refine ((hEnergy r).const_smul ‖rowMap (m := m) i‖).mono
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
  · funext θ
    ext β
    change (∑ i, n i • rowMap i (F (θ, 0))) β = _
    rw [rows_trace]
    have hTrace := (traceCLM n β).hasSum (hMode (θ, 0))
    change HasSum (fun z => traceCLM n β (mode (output n z (a z)) (phase n z) (θ, 0))) _ at hTrace
    simp only [normal_mode n hn] at hTrace
    have hI := Complex.reCLM.hasSum (TorusFourierInversion.proof d _ (hSmooth β) θ)
    change HasSum (fun z => (a z β * cellCharacter z θ).re) (h θ β) at hI
    exact hTrace.unique hI
  ·
    let μ := liftPowerMeasure d (s - 1)
    let v := κ ^ (-s / 2)
    have hv : 0 ≤ v := by positivity
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hquant (o : Option (Option (Fin d))) :
        LpBound 2 μ (o.elim F (fun j x => fderiv ℝ F x (liftAxis j)))
          ((1 + (d : ℝ) * m * L) * v * B) := by
      let W := o.elim F (fun j x => fderiv ℝ F x (liftAxis j))
      have hW : Continuous W := by
        cases o with
        | none => exact hF.continuous
        | some j =>
          exact (continuous_eval_const _).comp (hF.continuous_fderiv (by simp))
      have hscalar (i : Fin d) (β : Fin m) :
          eLpNorm (fun x => W x (i, β)) 2 μ ≤ ENNReal.ofReal (L * v * B) := by
        let c := fun z => o.elim 1 (fun j => phase n z (liftAxis j))
        let q := fun z => a z β * amplitude n (project n (lattice z)) i * c z
        have haxis (j : Option (Fin d)) : ‖liftAxis j‖ ≤ 1 := by
          cases j <;> simp [liftAxis, basis, EuclideanSpace.single, PiLp.norm_single]
        have hw (z : Fin d → ℤ) : 1 ≤ cellWeight z := by unfold cellWeight; linarith [norm_nonneg (lattice z)]
        have hc (z : Fin d → ℤ) : ‖c z‖ ≤ (4 * Real.pi + 1) * cellWeight z := by
          cases o with
          | none =>
            change ‖(1 : ℂ)‖ ≤ _
            rw [norm_one]
            exact (hw z).trans (le_mul_of_one_le_left (by unfold cellWeight; positivity)
              (by linarith [Real.pi_pos]))
          | some j =>
            exact ((phase n z).le_opNorm _).trans
              ((mul_le_of_le_one_right (norm_nonneg _) (haxis j)).trans ((phase_norm_le n hn z).trans
                (mul_le_mul_of_nonneg_right (by linarith) (by unfold cellWeight; positivity))))
        have hq (z : Fin d → ℤ) : ‖q z‖ ≤ K * cellWeight z * ‖a z β‖ := by
          simp only [q, norm_mul]
          calc
            _ ≤ ‖a z β‖ * 2 * ((4 * Real.pi + 1) * cellWeight z) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (amplitude_bound n _ hn i) (norm_nonneg _))
                (hc z) (norm_nonneg _) (by positivity)
            _ = _ := by dsimp [K]; ring
        have hrapid (k : ℕ) : Summable (fun z => cellWeight z ^ k * ‖q z‖) := by
          apply Summable.of_nonneg_of_le (fun z => by unfold cellWeight; positivity) _ ((hSumCoef (k + 1) β).mul_left K)
          intro z
          rw [pow_succ]
          exact (mul_le_mul_of_nonneg_left (hq z) (by unfold cellWeight; positivity)).trans_eq (by ring)
        refine scalar_energy n hκ hs hs₁.le hB₀ hK hd (hSmooth β) (component_jet hh.1 hB β)
          q (by simp [q, ha0]) hq hrapid ((coord i β).continuous.comp hW) ?_
        intro θ t ht
        have hr : ∀ z, (phase n z (θ, t)).re < 1 / 2 := by
          intro z
          rw [phase_re]
          have h : 0 ≤ rate n z := by unfold rate; positivity
          linarith [mul_nonneg h ht.le]
        cases o with
        | none =>
          convert (coord i β).hasSum (hMode (θ, t)) using 1
          case e'_6 => rfl
          funext z
          change _ = output n z (a z) (profile (phase n z (θ, t))) (i, β)
          rw [output_apply, profile_phase _ _ _ ht.le]
          congr 1
          dsimp [q, c]
          ring
        | some j =>
          let e := (coord i β).comp (ContinuousLinearMap.apply ℝ _ (liftAxis j))
          convert e.hasSum (hDiff (θ, t)) using 1
          case e'_6 => rfl
          funext z
          change _ = fderiv ℝ (mode (A z) (phase n z)) (θ, t) (liftAxis j) (i, β)
          rw [mode_deriv_exp _ _ (hr z), output_apply, ← profile_eq_exp (hr z) |>.eq_of_nhds,
            profile_phase _ _ _ ht.le]
          congr 1
          dsimp [q, c]
          ring
      have hsum : eLpNorm W 2 μ ≤ ENNReal.ofReal ((1 + (d : ℝ) * m * L) * v * B) := by
        refine (eLpNorm_mono_ae_real hW.aestronglyMeasurable (ae_of_all _ fun x =>
          norm_vec_le_sum (W x))).trans ?_
        calc
          _ ≤ ∑ j : Fin d × Fin m, eLpNorm (fun x => W x j) 2 μ := by
            rw [show (fun x => ∑ j : Fin d × Fin m, ‖W x j‖) =
              ∑ j : Fin d × Fin m, fun x => ‖W x j‖ by funext x; simp only [Finset.sum_apply]]
            refine (eLpNorm_sum_le (μ := μ) (s := Finset.univ)
              (f := fun j : Fin d × Fin m => fun x => ‖W x j‖)
              (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
            exact Finset.sum_le_sum fun j _ => (eLpNorm_norm (fun x => W x j)
              (show AEStronglyMeasurable (fun x => W x j) μ from
                ((coord j.1 j.2).continuous.comp hW).aestronglyMeasurable)).le
          _ ≤ ∑ _j : Fin d × Fin m, ENNReal.ofReal (L * v * B) :=
            Finset.sum_le_sum fun j _ => hscalar j.1 j.2
          _ ≤ _ := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
            apply ENNReal.ofReal_le_ofReal
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]
            nlinarith [mul_nonneg hv hB₀]
      have hnon : 0 ≤ (1 + (d : ℝ) * m * L) * v * B := by positivity
      have he : exponent 2 = 2 := by norm_num [exponent]
      change LpBound 2 μ W _
      rw [LpBound, normLp, he, lpNorm, memLp_iff]
      exact ⟨hsum.trans_lt ENNReal.ofReal_lt_top,
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq (ENNReal.toReal_ofReal hnon)⟩
    constructor
    · convert hquant none using 1
      funext x
      ext ⟨i, β⟩
      rfl
    · intro j
      convert hquant (some j) using 1
      funext x
      ext ⟨i, β⟩
      change fderiv ℝ (rowMap i ∘ F) x (liftAxis j) β = _
      rw [fderiv_comp x (rowMap i).differentiableAt (hF.differentiable (by simp) x),
        (rowMap i).fderiv]
      rfl
end BoundaryLayers
