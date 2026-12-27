/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Weights in the depth: the integral of the source over `(t,∞)` and its moments. Expansion paper, Section 6.4,
Steps 1 and 2. A power `-1/4` takes the place of Hardy's inequality. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerNext

variable {d m : ℕ} {T t : ℝ}

public theorem base_pos (hT : 1 ≤ T) (ht : 0 ≤ t) : 1 ≤ 1 + t / T :=
  le_add_of_nonneg_right (div_nonneg ht (by linarith))

public theorem weight_pos (hT : 1 ≤ T) (M : ℕ) (ht : 0 ≤ t) : 0 < layerWeight T M t :=
  inv_pos.2 (pow_pos (by linarith [base_pos hT ht]) M)

public theorem weight_zero (T : ℝ) (M : ℕ) : layerWeight T M 0 = 1 := by simp [layerWeight]

public theorem weight_succ (T : ℝ) (M : ℕ) (t : ℝ) :
    layerWeight T (M + 1) t = layerWeight T M t * (1 + t / T)⁻¹ := by
  unfold layerWeight
  rw [pow_succ, mul_inv]

public theorem weight_anti (hT : 1 ≤ T) (M : ℕ) {s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    layerWeight T M s ≤ layerWeight T M t := by
  have hT0 : 0 < T := by linarith
  refine inv_anti₀ (pow_pos (by linarith [base_pos hT ht]) M) (pow_le_pow_left₀ (by linarith [base_pos hT ht]) ?_ M)
  gcongr

public theorem weight_mono_order (hT : 1 ≤ T) (ht : 0 ≤ t) {M N : ℕ} (h : M ≤ N) :
    layerWeight T N t ≤ layerWeight T M t :=
  inv_anti₀ (pow_pos (by linarith [base_pos hT ht]) M) (pow_le_pow_right₀ (base_pos hT ht) h)

/-- The weight is comparable at comparable depths. -/
public theorem weight_half (hT : 1 ≤ T) (M : ℕ) {s : ℝ} (ht : 0 ≤ t) (hs : t / 2 ≤ s) :
    layerWeight T M s ≤ 2 ^ M * layerWeight T M t := by
  have hT0 : 0 < T := by linarith
  have hb := base_pos hT ht
  have h1 : (1 + t / T) / 2 ≤ 1 + s / T := by
    have h2 : t / 2 / T ≤ s / T := by gcongr
    have h3 : t / 2 / T = t / T / 2 := by ring
    linarith
  have h4 : 0 < 1 + s / T := by linarith
  have h5 : 0 < 1 + t / T := by linarith
  unfold layerWeight
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h5 M), inv_mul_le_iff₀ (pow_pos h4 M), ← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) M

/-- One power of the weight turns the factor `1/T` into `1/(1+t)`. -/
public theorem weight_div (hT : 1 ≤ T) (M : ℕ) (ht : 0 ≤ t) :
    layerWeight T (M + 1) t / T ≤ layerWeight T M t / (1 + t) := by
  have hT0 : 0 < T := by linarith
  have hb := base_pos hT ht
  have hw := weight_pos hT M ht
  rw [weight_succ, div_eq_mul_inv _ T, mul_assoc, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  rw [← mul_inv]
  refine inv_anti₀ (by linarith) ?_
  have : (1 + t * T⁻¹) * T = T + t := by field_simp
  rw [this]
  linarith

public theorem inv_pow_le_weight (hT : 1 ≤ T) (M : ℕ) (ht : 0 ≤ t) : ((1 + t) ^ M)⁻¹ ≤ layerWeight T M t := by
  have hb := base_pos hT ht
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) ?_ M)
  have : t / T ≤ t := div_le_self ht hT
  linarith

public theorem weight_le_inv_pow (hT : 1 ≤ T) (M : ℕ) (ht : 0 ≤ t) :
    layerWeight T M t ≤ T ^ M * ((1 + t) ^ M)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hb := base_pos hT ht
  unfold layerWeight
  rw [← div_eq_mul_inv, ← div_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ M
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith), one_mul]
  have : T * (1 + t / T) = T + t := by field_simp
  linarith

/-! ## The weight of the source -/

/-- The bound for the source in divergence form. -/
@[expose] public def srcWeight (T : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  ((1 + t) / T) ^ (-(1 / 4) : ℝ) * layerWeight T (M + 3) t

public theorem srcWeight_nonneg (hT : 1 ≤ T) (M : ℕ) (ht : 0 ≤ t) : 0 ≤ srcWeight T M t :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _) (weight_pos hT _ ht).le

private theorem inv_base_le (hT : 1 ≤ T) (ht : 0 ≤ t) : (1 + t / T)⁻¹ ≤ ((1 + t) / T) ^ (-(1 / 4) : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hb := base_pos hT ht
  have hx : 0 < (1 + t) / T := by positivity
  have hxy : (1 + t) / T ≤ 1 + t / T := by
    rw [add_div]
    have : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT
    linarith
  calc (1 + t / T)⁻¹ = (1 + t / T) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ (1 + t / T) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    _ ≤ ((1 + t) / T) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)

public theorem weight_le_src (hT : 1 ≤ T) (M : ℕ) (ht : 0 ≤ t) :
    layerWeight T (M + 4) t ≤ srcWeight T M t := by
  rw [show M + 4 = (M + 3) + 1 from rfl, weight_succ, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_base_le hT ht) (weight_pos hT _ ht).le

/-- The integral of the source over the depths larger than `t`. -/
public theorem tail_weight (hT : 1 ≤ T) (M : ℕ) (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => layerWeight T (M + 4) (t + u) / (1 + (t + u))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), layerWeight T (M + 4) (t + u) / (1 + (t + u)) ≤ 4 * srcWeight T M t := by
  have hT0 : 0 < T := by linarith
  let P : ℝ → ℝ := fun u => -4 * ((1 + (t + u)) / T) ^ (-(1 / 4) : ℝ)
  let P' : ℝ → ℝ := fun u => ((1 + (t + u)) / T) ^ (-(1 / 4) : ℝ) / (1 + (t + u))
  have hpos : ∀ u : ℝ, 0 ≤ u → 0 < 1 + (t + u) := fun u hu => by linarith
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt P (P' u) u := by
    intro u hu
    have hu : (0 : ℝ) ≤ u := hu
    have hp := hpos u hu
    have hx : (1 + (t + u)) / T ≠ 0 := (by positivity : 0 < (1 + (t + u)) / T).ne'
    have h1 : HasDerivAt (fun u : ℝ => (1 + (t + u)) / T) (1 / T) u :=
      (((hasDerivAt_id u).const_add t).const_add 1).div_const T
    have h2 := (h1.rpow_const (p := (-(1 / 4) : ℝ)) (Or.inl hx)).const_mul (-4)
    refine h2.congr_deriv ?_
    rw [Real.rpow_sub_one hx]
    dsimp only [P']
    field_simp
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ P' u := fun u hu => by
    have := hpos u (le_of_lt hu)
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) this.le
  have hlim : Tendsto P atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (1 + (t + u)) / T) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_id)).atTop_div_const hT0
    have h2 := ((tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).comp h1).const_mul (-4)
    rw [mul_zero] at h2
    exact h2
  have hint : IntegrableOn P' (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim
  have hval : ∫ u in Ioi (0 : ℝ), P' u = 4 * ((1 + t) / T) ^ (-(1 / 4) : ℝ) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
    simp [P]
  have hw := weight_pos hT (M + 3) ht
  have hle : ∀ u ∈ Ioi (0 : ℝ), layerWeight T (M + 4) (t + u) / (1 + (t + u)) ≤ layerWeight T (M + 3) t * P' u := by
    intro u hu
    have hu : (0 : ℝ) < u := hu
    have hp := hpos u hu.le
    have htu : 0 ≤ t + u := by linarith
    dsimp only [P']
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hp.le
    rw [show M + 4 = (M + 3) + 1 from rfl, weight_succ]
    exact mul_le_mul (weight_anti hT _ ht (by linarith)) (inv_base_le hT htu)
      (inv_nonneg.2 (by linarith [base_pos hT htu])) hw.le
  have hmeas : AEStronglyMeasurable (fun u : ℝ => layerWeight T (M + 4) (t + u) / (1 + (t + u)))
      (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold layerWeight
    fun_prop
  have hint2 : IntegrableOn (fun u : ℝ => layerWeight T (M + 4) (t + u) / (1 + (t + u))) (Ioi 0) := by
    refine Integrable.mono' (hint.const_mul (layerWeight T (M + 3) t)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [Real.norm_of_nonneg (div_nonneg (weight_pos hT _ (by linarith)).le (hpos u hu'.le).le)]
    exact hle u hu
  refine ⟨hint2, (setIntegral_mono_on hint2 (hint.const_mul _) measurableSet_Ioi hle).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, hval, srcWeight]
  ring

private def core (s : ℝ) : ℝ := s ^ (-(1 / 2) : ℝ) * ((1 + s) ^ 2)⁻¹

private theorem integrable_core : IntegrableOn core (Ioi 0) := by
  have hm : Measurable core := by
    unfold core
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h0 : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs.1.le _
    have h1 : 0 < 1 + s := by linarith [hs.1]
    rw [core, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hs.1])))
  · have h : IntegrableOn (fun s : ℝ => (1 + s ^ 2)⁻¹) (Ioi 1) := integrable_inv_one_add_sq.integrableOn
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : (1 : ℝ) < s := hs
    have h0 : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : s ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.le (by norm_num)
    rw [core, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity) h1).trans (inv_anti₀ (by positivity) (by nlinarith))

/-- The moments of the weight of the source. -/
public theorem src_moment : ∃ c : ℝ, 0 ≤ c ∧ ∀ (T : ℝ), 1 ≤ T → ∀ M a : ℕ, a ≤ M + 1 →
    IntegrableOn (fun t : ℝ => (t ^ a * srcWeight T M t) ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t ^ a * srcWeight T M t) ^ 2 ≤ (c * T ^ ((a : ℝ) + 1 / 2)) ^ 2 := by
  let I := ∫ s in Ioi (0 : ℝ), core s
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have hs : (0 : ℝ) < s := hs
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (by positivity)
  refine ⟨Real.sqrt I, Real.sqrt_nonneg _, fun T hT M a ha => ?_⟩
  have hT0 : 0 < T := by linarith
  have hle : ∀ t ∈ Ioi (0 : ℝ), (t ^ a * srcWeight T M t) ^ 2 ≤ T ^ (2 * a) * core (T⁻¹ * t) := by
    intro t ht
    have ht : (0 : ℝ) < t := ht
    set y := 1 + t / T with hy
    have hy1 : 1 ≤ y := base_pos hT ht.le
    have hx : 0 < (1 + t) / T := by positivity
    have hs : 0 < T⁻¹ * t := by positivity
    have e1 : (((1 + t) / T) ^ (-(1 / 4) : ℝ)) ^ 2 = ((1 + t) / T) ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have h1 : ((1 + t) / T) ^ (-(1 / 2) : ℝ) ≤ (T⁻¹ * t) ^ (-(1 / 2) : ℝ) := by
      refine Real.rpow_le_rpow_of_nonpos hs ?_ (by norm_num)
      rw [inv_mul_eq_div]
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    have h2 : (t ^ a * layerWeight T (M + 3) t) ^ 2 ≤ T ^ (2 * a) * ((1 + T⁻¹ * t) ^ 2)⁻¹ := by
      have e2 : 1 + T⁻¹ * t = y := by rw [inv_mul_eq_div]
      have h3 : t ^ a ≤ T ^ a * y ^ (M + 1) := by
        have h4 : t ≤ T * y := by
          rw [hy, mul_add, mul_one, mul_div_cancel₀ _ hT0.ne']
          linarith
        calc t ^ a ≤ (T * y) ^ a := pow_le_pow_left₀ ht.le h4 a
          _ = T ^ a * y ^ a := mul_pow _ _ _
          _ ≤ T ^ a * y ^ (M + 1) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 ha) (by positivity)
      have h5 : t ^ a * layerWeight T (M + 3) t ≤ T ^ a * y⁻¹ := by
        have hyM : 0 < y ^ (M + 3) := by positivity
        change t ^ a * (y ^ (M + 3))⁻¹ ≤ _
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hyM (by positivity)]
        calc t ^ a * y ≤ T ^ a * y ^ (M + 1) * y := by gcongr
          _ = T ^ a * y ^ (M + 2) := by ring
          _ ≤ T ^ a * y ^ (M + 3) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by omega)) (by positivity)
      rw [e2]
      calc (t ^ a * layerWeight T (M + 3) t) ^ 2 ≤ (T ^ a * y⁻¹) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by positivity) (weight_pos hT _ ht.le).le) h5 2
        _ = T ^ (2 * a) * (y ^ 2)⁻¹ := by rw [mul_pow, inv_pow, ← pow_mul, mul_comm a 2]
    calc (t ^ a * srcWeight T M t) ^ 2
        = ((1 + t) / T) ^ (-(1 / 2) : ℝ) * (t ^ a * layerWeight T (M + 3) t) ^ 2 := by
          rw [← e1, srcWeight]; ring
      _ ≤ (T⁻¹ * t) ^ (-(1 / 2) : ℝ) * (T ^ (2 * a) * ((1 + T⁻¹ * t) ^ 2)⁻¹) :=
          mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hs.le _)
      _ = T ^ (2 * a) * core (T⁻¹ * t) := by rw [core]; ring
  have hcore : IntegrableOn (fun t : ℝ => core (T⁻¹ * t)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff core 0 (inv_pos.2 hT0)).2 (by simpa using integrable_core)
    exact this
  have hm : AEStronglyMeasurable (fun t : ℝ => (t ^ a * srcWeight T M t) ^ 2) (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold srcWeight layerWeight
    fun_prop
  have hint : IntegrableOn (fun t : ℝ => (t ^ a * srcWeight T M t) ^ 2) (Ioi 0) := by
    refine Integrable.mono' (hcore.const_mul (T ^ (2 * a))) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle t ht
  refine ⟨hint, (setIntegral_mono_on hint (hcore.const_mul _) measurableSet_Ioi hle).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi core 0 (inv_pos.2 hT0), mul_zero, inv_inv, smul_eq_mul,
    mul_pow, Real.sq_sqrt hI, ← Real.rpow_natCast (T ^ ((a : ℝ) + 1 / 2)), ← Real.rpow_mul hT0.le]
  have e : ((a : ℝ) + 1 / 2) * ((2 : ℕ) : ℝ) = ((2 * a + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_natCast, pow_succ]
  ring

/-! ## Moments of functions with a pointwise bound -/

private instance : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩

private theorem ae_pos (d : ℕ) : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
  (Measure.quasiMeasurePreserving_snd (μ := torus d) (ν := volume.restrict (Ioi (0 : ℝ)))).ae
    (ae_restrict_mem measurableSet_Ioi)

private theorem eLpNorm_profile {w : ℝ → ℝ} (hw : Measurable w) {A : ℝ} (hA : 0 ≤ A)
    (hint : IntegrableOn (fun t => w t ^ 2) (Ioi 0)) (hb : ∫ t in Ioi (0 : ℝ), w t ^ 2 ≤ A ^ 2) :
    eLpNorm (fun z : Point d × ℝ => w z.2) 2 (cylinderMeasure d) ≤ ENNReal.ofReal A := by
  have h1 : eLpNorm (w ∘ Prod.snd) 2 (cylinderMeasure d) = eLpNorm w 2 (volume.restrict (Ioi (0 : ℝ))) :=
    eLpNorm_comp_measurePreserving hw.aestronglyMeasurable (measurePreserving_snd (μ := torus d))
  change eLpNorm (w ∘ Prod.snd) 2 (cylinderMeasure d) ≤ _
  rw [h1]
  have h2 : eLpNorm w 2 (volume.restrict (Ioi (0 : ℝ))) ^ 2 = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), w t ^ 2) := by
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := w) (μ := volume.restrict (Ioi (0 : ℝ))) (p := 2) (by norm_num)
      hw.aestronglyMeasurable
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    have h4 : ∀ t, ‖w t‖ₑ ^ 2 = ENNReal.ofReal (w t ^ 2) := fun t => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    simp only [← h4]
    simpa using h3
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1 ?_
  rw [h2, ← ENNReal.ofReal_pow hA]
  exact ENNReal.ofReal_le_ofReal hb

/-- Pointwise bounds with a square integrable profile bound the moments. -/
public theorem momentNorm_le_profile {w : ℝ → ℝ} (hw : Measurable w) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hint : IntegrableOn (fun t => w t ^ 2) (Ioi 0)) (hb : ∫ t in Ioi (0 : ℝ), w t ^ 2 ≤ A ^ 2) (a r : ℕ)
    {F : Fin d → LiftFunction d m}
    (h : ∀ i, ∀ j ≤ r, ∀ z ∈ cylinder d, ‖z.2 ^ a • iteratedFDeriv ℝ j (F i) z‖ ≤ B * w z.2) :
    momentNorm a r F ≤ d * (r + 1) * (B * A) := by
  have h1 : ∀ i, ∀ j ∈ Finset.range (r + 1),
      normLp 2 (cylinderMeasure d) (fun z => z.2 ^ a • iteratedFDeriv ℝ j (F i) z) ≤ B * A := by
    intro i j hj
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have he : exponent 2 = 2 := by simp [exponent]
    unfold normLp
    rw [he]
    by_cases hm : AEStronglyMeasurable (fun z => z.2 ^ a • iteratedFDeriv ℝ j (F i) z) (cylinderMeasure d)
    · rw [← toReal_eLpNorm]
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB hA) ?_
      have h2 : eLpNorm (fun z => z.2 ^ a • iteratedFDeriv ℝ j (F i) z) 2 (cylinderMeasure d) ≤
          eLpNorm (B • fun z : Point d × ℝ => w z.2) 2 (cylinderMeasure d) :=
        eLpNorm_mono_ae_real hm ((ae_pos d).mono fun z hz => h i j hj' z (le_of_lt hz))
      refine h2.trans ?_
      rw [eLpNorm_const_smul, ENNReal.ofReal_mul hB, Real.enorm_of_nonneg hB]
      gcongr
      exact eLpNorm_profile hw hA hint hb
    · rw [lpNorm_of_not_aestronglyMeasurable hm]
      exact mul_nonneg hB hA
  unfold momentNorm
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (h1 i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

public theorem measurable_src (T : ℝ) (M a : ℕ) : Measurable fun t : ℝ => t ^ a * srcWeight T M t := by
  unfold srcWeight layerWeight
  fun_prop

end BoundaryLayers.LayerNext
