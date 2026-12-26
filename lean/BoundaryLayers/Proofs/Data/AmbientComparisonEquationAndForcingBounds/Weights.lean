/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Data.Comparison
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Calculus
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Positive-ray integrals for the direct primitive and the weighted norm.
SZ17 L935–939 and L1736–1743. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers.DataComparisonAux

variable {d : ℕ}

@[expose] public def comparisonKernel (a b κ t : ℝ) : ℝ :=
  t ^ (a - 1) * (1 + κ * t) ^ (-b)

private theorem comparisonKernel_integrable {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    IntegrableOn (comparisonKernel a b 1) (Ioi 0) := by
  let f := comparisonKernel a b 1
  have hc : ContinuousOn f (Ioi 0) := by
    intro x hx
    have h₁ : 0 < x := hx
    have h₂ : 0 < 1 + (1 : ℝ) * x := by positivity
    exact ((continuousAt_id.rpow_const (Or.inl h₁.ne')).mul
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
        (Or.inl h₂.ne'))).continuousWithinAt
  have hn (t : ℝ) (ht : 0 < t) : ‖f t‖ = f t := by
    exact Real.norm_of_nonneg (by unfold f comparisonKernel; positivity)
  have hi₁ : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2
      (show -1 < a - 1 by linarith)
    refine h.mono' ((hc.mono (fun _ hx => hx.1)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [hn t ht.1]
    change t ^ (a - 1) * (1 + 1 * t) ^ (-b) ≤ _
    have ht₀ : 0 < t := ht.1
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht₀.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hi₂ : IntegrableOn f (Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h := integrableOn_Ioi_rpow_of_lt (a := a - 1 - b) (by linarith) zero_lt_one
    refine h.mono' ((hc.mono (fun _ hx => zero_lt_one.trans hx)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht
    rw [hn t ht₀, sub_eq_add_neg, Real.rpow_add ht₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht₀
      (by linarith) (by linarith)) (by positivity)
  exact (hi₁.union hi₂).mono_set (fun t ht => by
    by_cases h : t < 1
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (le_of_not_gt h))

private theorem comparisonKernel_scaled (a b : ℝ) {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    comparisonKernel a b κ t = κ ^ (1 - a) * comparisonKernel a b 1 (κ * t) := by
  unfold comparisonKernel
  rw [one_mul, Real.mul_rpow hκ.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hκ]
  simp

private theorem comparisonKernel_scale {a b κ : ℝ} (ha : 0 < a) (hb : a < b) (hκ : 0 < κ) :
    IntegrableOn (comparisonKernel a b κ) (Ioi 0) ∧
      (∫ t in Ioi 0, comparisonKernel a b κ t) =
        κ ^ (-a) * ∫ t in Ioi 0, comparisonKernel a b 1 t := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff (comparisonKernel a b 1) 0 hκ).2
    (by simpa only [mul_zero] using comparisonKernel_integrable ha hb)
  have hs : IntegrableOn (fun t : ℝ => κ ^ (1 - a) * comparisonKernel a b 1 (κ * t))
      (Ioi 0) := hi.const_mul _
  refine ⟨hs.congr_fun (fun t ht => (comparisonKernel_scaled a b hκ ht).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => comparisonKernel_scaled a b hκ ht),
    integral_const_mul, integral_comp_mul_left_Ioi _ _ hκ, mul_zero, smul_eq_mul, ← mul_assoc]
  rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]
  congr 2
  ring

public theorem integral_comparison_tail {η κ : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun a : ℝ => (1 + a) ^ (η - 1) * (1 + κ * a) ^ (-4 : ℝ)) (Ioi t) ∧
    (∫ a in Ioi t, (1 + a) ^ (η - 1) * (1 + κ * a) ^ (-4 : ℝ)) ≤
      (∫ a in Ioi 0, comparisonKernel η 2 1 a) * κ ^ (-η) * (1 + κ * t) ^ (-2 : ℝ) := by
  obtain ⟨hi, he⟩ := comparisonKernel_scale hη (by linarith : η < 2) hκ
  let W := (1 + κ * t) ^ (-2 : ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hsub : Ioi t ⊆ Ioi (0 : ℝ) := fun a ha => ht.trans_lt ha
  have hmaj (a : ℝ) (ha : t < a) :
      (1 + a) ^ (η - 1) * (1 + κ * a) ^ (-4 : ℝ) ≤ W * comparisonKernel η 2 κ a := by
    have ha₀ := ht.trans_lt ha
    have hbase : 0 < 1 + κ * a := by positivity
    rw [show (-4 : ℝ) = -2 + -2 by norm_num, Real.rpow_add hbase]
    unfold comparisonKernel
    calc
      _ ≤ a ^ (η - 1) * ((1 + κ * a) ^ (-2 : ℝ) * W) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos ha₀ (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr ha.le)]) (by norm_num))
            (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hf : ContinuousOn (fun a : ℝ => (1 + a) ^ (η - 1) * (1 + κ * a) ^ (-4 : ℝ)) (Ioi t) := by
    intro a ha
    have ha₀ : 0 < a := hsub ha
    have h₁ : (0 : ℝ) < 1 + a := by positivity
    have h₂ : (0 : ℝ) < 1 + κ * a := by positivity
    exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h₁.ne')).mul
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
        (Or.inl h₂.ne'))).continuousWithinAt
  have hi' := (hi.mono_set hsub).const_mul W
  have hfin := hi'.mono' (hf.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => by
      have ha₀ : 0 < a := hsub ha
      rw [Real.norm_of_nonneg (by positivity)]
      exact hmaj a ha)
  refine ⟨hfin, (setIntegral_mono_on hfin hi' measurableSet_Ioi hmaj).trans ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ W * (∫ a in Ioi 0, comparisonKernel η 2 κ a) := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => by
        unfold comparisonKernel; have : 0 < a := ha; positivity)
        (Eventually.of_forall hsub)) hW
    _ = _ := by rw [he]; dsimp [W]; ring

@[expose] public def layerWeight (κ q t : ℝ) : ℝ := (1 + κ * t) ^ (-q)
@[expose] public def forcingWeight (κ η t : ℝ) : ℝ := (1 + t) ^ (η - 1) * layerWeight κ 4 t

public theorem layerWeight_nonneg {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (q : ℝ) :
    0 ≤ layerWeight κ q t := Real.rpow_nonneg (by positivity) _

public theorem layerWeight_mono {κ t p q : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hpq : p ≤ q) : layerWeight κ q t ≤ layerWeight κ p t :=
  Real.rpow_le_rpow_of_exponent_le (by nlinarith) (neg_le_neg hpq)

public theorem forcingWeight_loss {κ η t : ℝ} (hκ : 0 < κ) (hk : κ ≤ 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) (ht : 0 ≤ t) :
    (1 + t) * forcingWeight κ η t ≤ κ ^ (-η) * layerWeight κ 3 t := by
  have hb : 0 < 1 + κ * t := by positivity
  have ht' : 0 < 1 + t := by positivity
  have hq : κ * (1 + t) ≤ 1 + κ * t := by nlinarith
  have hm : (1 + t) ^ η ≤ κ ^ (-η) * (1 + κ * t) ^ η := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ κ * (1 + t)) hq hη.le
    rw [Real.mul_rpow hκ.le ht'.le] at h
    rw [Real.rpow_neg hκ.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hκ η)]
    simpa [mul_comm] using h
  calc
    _ = (1 + t) ^ η * layerWeight κ 4 t := by
      unfold forcingWeight
      calc
        _ = (1 + t) ^ (1 : ℝ) * ((1 + t) ^ (η - 1) * layerWeight κ 4 t) := by rw [Real.rpow_one]
        _ = _ := by rw [← mul_assoc, ← Real.rpow_add ht']; ring_nf
    _ ≤ (κ ^ (-η) * (1 + κ * t) ^ η) * layerWeight κ 4 t :=
      mul_le_mul_of_nonneg_right hm (layerWeight_nonneg hκ.le ht _)
    _ ≤ _ := by
      unfold layerWeight
      rw [mul_assoc, ← Real.rpow_add hb]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by nlinarith [mul_nonneg hκ.le ht]) (by linarith)) (by positivity)

public theorem weighted_radial_bound {E : Type*} [NormedAddCommGroup E]
    {f : Point d × ℝ → E} {A κ s : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ) (hs : 0 < s) (hs' : s < 1)
    (hm : AEStronglyMeasurable f (cylinderMeasure d))
    (hb : ∀ z ∈ cylinder d, ‖f z‖ ≤ A * layerWeight κ 2 z.2) :
    LpBound 2 (liftPowerMeasure d (s - 1)) f
      (A * κ ^ (-s / 2) * Real.sqrt (∫ t in Ioi 0, comparisonKernel s 4 1 t)) := by
  let := torus_finite d
  let μ := cylinderMeasure d
  let w := fun z : Point d × ℝ => ENNReal.ofReal (z.2 ^ (s - 1))
  have hw : Measurable w := by unfold w; fun_prop
  have hwt : ∀ᵐ z ∂μ, w z < (∞ : ℝ≥0∞) := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hν : AEStronglyMeasurable f (μ.withDensity w) :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨hi, he⟩ := comparisonKernel_scale hs (by linarith : s < 4) hκ
  let K := ∫ t in Ioi (0 : ℝ), comparisonKernel s 4 1 t
  have hK : 0 ≤ K := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : 0 < t := ht
    unfold comparisonKernel
    positivity
  let J := fun z : Point d × ℝ => A ^ 2 * comparisonKernel s 4 κ z.2
  have hJ : Integrable J μ := (hi.const_mul (A ^ 2)).comp_snd (torus d)
  have hdom : ∀ᵐ z ∂μ, (w z).toReal * ‖f z‖ ^ 2 ≤ J z := by
    filter_upwards [cylinder_ae d] with z hz
    have ht : 0 ≤ z.2 := hz
    have hwt' : 0 ≤ z.2 ^ (s - 1) := Real.rpow_nonneg ht _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2
    rw [show (w z).toReal = z.2 ^ (s - 1) from ENNReal.toReal_ofReal hwt']
    refine (mul_le_mul_of_nonneg_left h hwt').trans_eq ?_
    unfold J comparisonKernel layerWeight
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + κ * z.2)]
    norm_num
    ring
  have hsq : Integrable (fun z => ‖f z‖ ^ 2) (μ.withDensity w) := by
    refine (integrable_withDensity_iff_integrable_smul' hw hwt).2 (hJ.mono' ?_ ?_)
    · change AEStronglyMeasurable ((fun x => (w x).toReal) * (fun x => ‖f x‖) ^ (2 : ℕ)) μ
      exact hw.ennreal_toReal.aestronglyMeasurable.mul (hm.norm.pow 2)
    · filter_upwards [hdom] with z hz
      simpa only [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))] using hz
  change LpBound 2 (μ.withDensity w) f _
  refine ⟨by simpa [exponent] using (memLp_two_iff_integrable_sq_norm hν).2 hsq, ?_⟩
  have hI : (∫ z, J z ∂μ) = A ^ 2 * (κ ^ (-s) * K) := by
    have hprod : (∫ z, (1 : ℝ) * (A ^ 2 * comparisonKernel s 4 κ z.2) ∂μ) =
        (∫ θ : Point d, (1 : ℝ) ∂torus d) * ∫ t in Ioi (0 : ℝ), A ^ 2 * comparisonKernel s 4 κ t :=
      integral_prod_mul (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))
        (fun _ => (1 : ℝ)) (fun t => A ^ 2 * comparisonKernel s 4 κ t)
    simpa only [one_mul, integral_const, Measure.real, (TorusQuotientMeasure.proof d).2,
      ENNReal.toReal_one, one_smul, integral_const_mul, he, K, J] using hprod
  have hInt : (∫ z, ‖f z‖ ^ 2 ∂μ.withDensity w) ≤ A ^ 2 * (κ ^ (-s) * K) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw hwt, ← hI]
    exact integral_mono_ae ((integrable_withDensity_iff_integrable_smul' hw hwt).1 hsq)
      hJ hdom
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, hp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hν]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_sqrt hInt).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow (κ ^ (-s)), ← Real.rpow_mul hκ.le, mul_assoc]
  congr 3
  ring

end BoundaryLayers.DataComparisonAux
