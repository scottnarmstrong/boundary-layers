/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The comparison profile for the differences of one cone. -/

public section

open MeasureTheory Set Module
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

namespace ConeSpaces

/-- The fixed comparison profile: one in the unit ball and `‖y‖ ^ (1 - J)` outside. -/
private def tail (D J : ℕ) (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (max 1 ‖y‖) ^ (-((J : ℝ) - 1))

private theorem tail_nonneg (D J : ℕ) (y : EuclideanSpace ℝ (Fin D)) : 0 ≤ tail D J y :=
  Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _

private theorem tail_continuous (D J : ℕ) : Continuous (tail D J) := by
  refine Continuous.rpow_const (by fun_prop) fun y => Or.inl ?_
  exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

private theorem tail_rpow_integrable (D J : ℕ) (p : ℝ) (hp : 0 < p) (hJ : (D : ℝ) < ((J : ℝ) - 1) * p) :
    Integrable (fun y => tail D J y ^ p) volume := by
  set r : ℝ := ((J : ℝ) - 1) * p with hr
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.cast_nonneg D) hJ
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin D) => (2 : ℝ) ^ r * (1 + ‖y‖) ^ (-r)) volume :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hJ)).const_mul _
  refine hint.mono' ((tail_continuous D J).rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hm : (0 : ℝ) ≤ max 1 ‖y‖ := le_trans zero_le_one (le_max_left _ _)
  have h1 : (1 + ‖y‖) / 2 ≤ max 1 ‖y‖ := by
    have := le_max_left (1 : ℝ) ‖y‖
    have := le_max_right (1 : ℝ) ‖y‖
    linarith
  have h2 : tail D J y ^ p = (max 1 ‖y‖) ^ (-r) := by
    rw [tail, ← Real.rpow_mul hm, hr, neg_mul]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (tail_nonneg D J y) _), h2]
  calc (max 1 ‖y‖) ^ (-r) ≤ ((1 + ‖y‖) / 2) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = (2 : ℝ) ^ r * (1 + ‖y‖) ^ (-r) := by
        rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

/-- The `L^p` norm of the rescaled comparison profile. -/
private theorem eLpNorm_scaled (D J : ℕ) (p : ℝ) (hp : 1 ≤ p) (hJ : (D : ℝ) < ((J : ℝ) - 1) * p)
    (a : EuclideanSpace ℝ (Fin D)) (M t : ℝ) (hM : 0 ≤ M) (ht : 0 < t) :
    eLpNorm (fun x => M * t * tail D J (t⁻¹ • (x - a))) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (M * t ^ (1 + D / p) * (∫ y, tail D J y ^ p) ^ p⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hI := tail_rpow_integrable D J p hp0 hJ
  have hI0 : 0 ≤ ∫ y, tail D J y ^ p :=
    integral_nonneg fun y => Real.rpow_nonneg (tail_nonneg D J y) _
  set g := fun x => M * t * tail D J (t⁻¹ • (x - a)) with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (mul_nonneg hM ht.le) (tail_nonneg D J _)
  have hgc : Continuous g := by
    have := tail_continuous D J
    fun_prop
  have hpow : (fun x => ‖g x‖ ^ p) = fun x => (M * t) ^ p * tail D J (t⁻¹ • (x - a)) ^ p := by
    funext x
    rw [Real.norm_of_nonneg (hg0 x), hg,
      Real.mul_rpow (mul_nonneg hM ht.le) (tail_nonneg D J _)]
  have hint : Integrable (fun x => ‖g x‖ ^ p) volume := by
    rw [hpow]
    exact (((hI.comp_smul (inv_ne_zero ht.ne')).comp_sub_right a)).const_mul _
  have hmem : MemLp g (ENNReal.ofReal p) volume := by
    refine (integrable_norm_rpow_iff hgc.aestronglyMeasurable (by simpa using hp0)
      ENNReal.ofReal_ne_top).1 ?_
    rwa [ENNReal.toReal_ofReal hp0.le]
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, hpow, integral_const_mul,
    integral_sub_right_eq_self (fun x => tail D J (t⁻¹ • x) ^ p) a,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y => tail D J y ^ p) ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [Real.mul_rpow (by positivity) (mul_nonneg (by positivity) hI0),
    Real.mul_rpow (by positivity) hI0, Real.rpow_rpow_inv (mul_nonneg hM ht.le) hp0.ne',
    Real.rpow_add ht, Real.rpow_one, ← Real.rpow_natCast t D, ← Real.rpow_mul ht.le, ← div_eq_mul_inv]
  ring

end ConeSpaces

end BoundaryLayers
