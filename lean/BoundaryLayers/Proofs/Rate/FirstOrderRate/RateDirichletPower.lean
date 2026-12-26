/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Powered Dirichlet estimate by interpolation, AKMP L267–301 and SZ16 L343–355. -/

open MeasureTheory Set
open scoped ENNReal

namespace BoundaryLayers

private theorem normLp_power_eq_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {q : ℝ}
    (hq : 0 < q) (hf : AEStronglyMeasurable f μ) :
    normLp q μ f ^ q = ∫ x, ‖f x‖ ^ q ∂μ := by
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ q ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [normLp, lpNorm_eq_integral_norm_rpow_toReal (by
    simpa [exponent, ENNReal.ofReal_eq_zero] using hq) (by simp [exponent]) hf]
  rw [exponent, ENNReal.toReal_ofReal hq.le, ← Real.rpow_mul hnonneg,
    inv_mul_cancel₀ hq.ne', Real.rpow_one]

public theorem RateDirichletPower.proof : RateDirichletPower.Stmt := by
  intro d m Ω A H g gbar hsup hl2 q δ hq hδ
  obtain ⟨B, hB, hsup⟩ := hsup
  obtain ⟨C, hC, hl2⟩ := hl2 (δ / 2) (by positivity)
  refine ⟨B ^ (q - 2) * C ^ 2, by positivity, ?_⟩
  intro ε hε u u₀ hu hu₀
  let f := u - u₀
  change MemLp f (exponent q) (bulk Ω) ∧ _
  obtain ⟨htop, hnorm⟩ := hsup ε hε u u₀ hu hu₀
  obtain ⟨h₂, hrate⟩ := hl2 ε hε u u₀ hu hu₀
  let : IsFiniteMeasure (bulk Ω) :=
    ⟨by simpa [bulk] using Ω.bounded.measure_lt_top (μ := volume)⟩
  have hqpos : 0 < q := by linarith
  have hfq : MemLp f (exponent q) (bulk Ω) := htop.mono_exponent le_top
  refine ⟨hfq, ?_⟩
  change normLp q (bulk Ω) f ^ q ≤ _
  rw [normLp_power_eq_integral hqpos hfq.aestronglyMeasurable]
  have hp : ∀ᵐ x ∂bulk Ω, ‖f x‖ ^ q ≤ B ^ (q - 2) * ‖f x‖ ^ (2 : ℝ) := by
    filter_upwards [ae_le_lpNorm_exponent_top htop] with x hx
    by_cases hz : ‖f x‖ = 0
    · simp [hz, Real.zero_rpow hqpos.ne']
    · have hpos := lt_of_le_of_ne (norm_nonneg (f x)) (Ne.symm hz)
      have hsplit : q = (q - 2) + 2 := by ring
      calc
        ‖f x‖ ^ q = ‖f x‖ ^ (q - 2) * ‖f x‖ ^ (2 : ℝ) := by
          rw [← Real.rpow_add hpos]
          rw [← hsplit]
        _ ≤ B ^ (q - 2) * ‖f x‖ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (hx.trans hnorm) (sub_nonneg.mpr hq))
            (Real.rpow_nonneg (norm_nonneg _) _)
  have hIntq := hfq.integrable_norm_rpow (by simpa [exponent, ENNReal.ofReal_eq_zero] using hqpos)
    (by simp [exponent])
  have hInt₂ := h₂.integrable_norm_rpow (by norm_num [exponent]) (by simp [exponent])
  simp only [exponent, ENNReal.toReal_ofReal hqpos.le] at hIntq
  norm_num [exponent] at hInt₂
  calc
    (∫ x, ‖f x‖ ^ q ∂bulk Ω) ≤ ∫ x, B ^ (q - 2) * ‖f x‖ ^ (2 : ℝ) ∂bulk Ω :=
      integral_mono_ae hIntq (by simpa only [Real.rpow_two, f, Pi.sub_apply] using hInt₂.const_mul (B ^ (q - 2))) hp
    _ = B ^ (q - 2) * normLp 2 (bulk Ω) f ^ 2 := by
      rw [integral_const_mul, ← normLp_power_eq_integral (by norm_num : (0 : ℝ) < 2)
        h₂.aestronglyMeasurable, Real.rpow_two]
    _ ≤ B ^ (q - 2) * (C * ε ^ (lowDimensionalBase d - δ / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hrate _) (by positivity)
    _ = B ^ (q - 2) * C ^ 2 * ε ^ (optimalBase d - δ) := by
      have hbase : 2 * lowDimensionalBase d = optimalBase d := by
        by_cases hd : d = 2 <;> norm_num [lowDimensionalBase, optimalBase, hd]
      rw [mul_pow, ← Real.rpow_mul_natCast hε.1.le]
      push_cast
      rw [show (lowDimensionalBase d - δ / 2) * 2 = optimalBase d - δ by linarith]
      ring

end BoundaryLayers
