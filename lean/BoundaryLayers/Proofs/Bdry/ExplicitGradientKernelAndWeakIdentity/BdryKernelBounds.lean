/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Potential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Explicit gradient kernel, PROOF §5.2.
Compare the order-one singularity in SLN L2017–2028. -/

open MeasureTheory Set Metric
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private def normalizer (d : ℕ) : ℝ :=
  ((d : ℝ) * (volume (ball (0 : Point d) 1)).toReal)⁻¹

private theorem power_of_sq (x : Point d) (p : ℝ) :
    (‖x‖ ^ 2) ^ p = ‖x‖ ^ (2 * p) := by
  rw [Real.rpow_mul (norm_nonneg x), Real.rpow_two]

public theorem bdryKernel_measurable : Measurable (bdryLaplaceGradient : Point d → Point d) := by
  unfold bdryLaplaceGradient
  fun_prop

private theorem kernel_norm (x : Point d) (hx : x ≠ 0) :
    ‖bdryLaplaceGradient x‖ = normalizer d * ‖x‖ ^ (1 - (d : ℝ)) := by
  have hc : 0 ≤ normalizer d := by unfold normalizer; positivity
  change ‖(normalizer d * ‖x‖ ^ (-(d : ℝ))) • x‖ = _
  rw [norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _)),
    mul_assoc, ← Real.rpow_add_one (norm_ne_zero_iff.mpr hx)]
  congr 2
  ring

private theorem kernel_smooth :
    ContDiffOn ℝ ∞ (bdryLaplaceGradient : Point d → Point d) ({0}ᶜ : Set (Point d)) := by
  have hp : ContDiffOn ℝ ∞ (fun x : Point d => (‖x‖ ^ 2) ^ (-(d : ℝ) / 2))
      ({0}ᶜ : Set (Point d)) :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := Point d) (n := ∞)).contDiffOn.rpow_const_of_ne (by
      intro x hx
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hx)))
  have he (x : Point d) : (‖x‖ ^ 2) ^ (-(d : ℝ) / 2) = ‖x‖ ^ (-(d : ℝ)) := by
    rw [power_of_sq]
    congr 1
    ring
  change ContDiffOn ℝ ∞ (fun x : Point d => (normalizer d * ‖x‖ ^ (-(d : ℝ))) • x) _
  simp_rw [← he]
  exact (contDiffOn_const.mul hp).smul contDiffOn_id

private theorem kernel_fderiv (x : Point d) (hx : x ≠ 0) (v : Point d) :
    fderiv ℝ bdryLaplaceGradient x v =
      (normalizer d * ‖x‖ ^ (-(d : ℝ))) • v +
      (normalizer d * (-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ) - 2) * inner ℝ x v) • x := by
  let p : ℝ := -(d : ℝ) / 2
  have hn := norm_ne_zero_iff.mpr hx
  have hp := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 hn))
  have h := ((hasFDerivAt_const (normalizer d) x).mul hp).smul (hasFDerivAt_id x)
  have hpow (y : Point d) : (‖y‖ ^ 2) ^ p = ‖y‖ ^ (-(d : ℝ)) := by
    rw [power_of_sq, show 2 * p = -(d : ℝ) by dsimp [p]; ring]
  have he : (((fun _ : Point d => normalizer d) *
      fun y => (‖y‖ ^ 2) ^ p) • (id : Point d → Point d)) =
      bdryLaplaceGradient := by
    funext y
    change (normalizer d * (‖y‖ ^ 2) ^ p) • y = bdryLaplaceGradient y
    rw [hpow]
    rfl
  rw [he] at h
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, zero_apply, smul_zero,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, smul_eq_mul, hpow]
  rw [power_of_sq, show 2 * (p - 1) = -(d : ℝ) - 2 by dsimp [p]; ring]
  congr 1
  congr 1
  dsimp [p]
  ring

private theorem kernel_fderiv_bound (x : Point d) (hx : x ≠ 0) :
    ‖fderiv ℝ bdryLaplaceGradient x‖ ≤
      (normalizer d * (1 + d)) * ‖x‖ ^ (-(d : ℝ)) := by
  have hc : 0 ≤ normalizer d := by unfold normalizer; positivity
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hn := norm_pos_iff.mpr hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [kernel_fderiv x hx v]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, abs_neg,
    abs_of_nonneg hd, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ normalizer d * ‖x‖ ^ (-(d : ℝ)) * ‖v‖ +
        normalizer d * d * ‖x‖ ^ (-(d : ℝ) - 2) * (‖x‖ * ‖v‖) * ‖x‖ := by
      gcongr
      exact abs_real_inner_le_norm x v
    _ = _ := by
      have hp : ‖x‖ ^ (-(d : ℝ) - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (-(d : ℝ)) := by
        rw [← Real.rpow_two ‖x‖, ← Real.rpow_add hn]
        congr 1
        ring
      linear_combination (normalizer d * d * ‖v‖) * hp

/-- Local integrability and the two off-origin kernel bounds of PROOF §5.2. -/
public theorem BdryKernelBounds.proof : BdryKernelBounds.Stmt := by
  intro d hd
  have hdim : Module.finrank ℝ (Point d) = d := by simp [Point]
  have hc : 0 < normalizer d := by
    unfold normalizer
    apply inv_pos.mpr
    exact mul_pos (by exact_mod_cast (show 0 < d by omega))
      (ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)
  refine ⟨normalizer d * (1 + d), by positivity, ?_, kernel_smooth, ?_⟩
  · have : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    apply locallyIntegrable_of_norm_le_rpow (C := normalizer d) (α := (d : ℝ) - 1)
      (by omega) (by rw [hdim]; linarith) ?_ bdryKernel_measurable.aestronglyMeasurable
    filter_upwards [(volume : Measure (Point d)).ae_ne 0] with x hx
    rw [kernel_norm x hx, neg_sub]
  · intro x hx
    refine ⟨?_, kernel_fderiv_bound x hx⟩
    rw [kernel_norm x hx]
    have hC : normalizer d ≤ normalizer d * (1 + d) := by
      nth_rw 1 [← mul_one (normalizer d)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg d)) hc.le
    exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _)

end BoundaryLayers
