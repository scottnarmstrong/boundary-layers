/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.ExtensionOfTheHomogenizedGradientAndMollification.MollifyL2
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! One derivative on the smoothing kernel, with the inverse-scale bound of
SLN L2140–2143. -/

open MeasureTheory Measure Set Metric Function ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

noncomputable section

namespace BoundaryLayers.BdrySmoothing

variable {d : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem scaled_bump_deriv {a : ℝ} (ha : 0 < a) (y : Point d) :
    fderiv ℝ ((bump d a ha).normed volume) (a • y) =
      (a⁻¹ ^ d * a⁻¹) • fderiv ℝ ((bump d 1 one_pos).normed volume) y := by
  rw [← mollifier_eq_bump ha]
  let k := (bump d 1 one_pos).normed (volume : Measure (Point d))
  change fderiv ℝ (fun x => (a⁻¹ ^ d : ℝ) * k (a⁻¹ • x)) (a • y) = _
  have he : a⁻¹ • (a • y) = y := by simp [smul_smul, ha.ne']
  have hks : ContDiff ℝ ∞ k := (bump d 1 one_pos).contDiff_normed
  have hk : DifferentiableAt ℝ k (a⁻¹ • (a • y)) := hks.differentiable (by simp) _
  have hcomp : DifferentiableAt ℝ (fun x : Point d => k (a⁻¹ • x)) (a • y) :=
    hk.comp _ (a⁻¹ • ContinuousLinearMap.id ℝ (Point d)).differentiableAt
  change fderiv ℝ (fun t => (a⁻¹ ^ d : ℝ) • k (a⁻¹ • t)) (a • y) =
    (a⁻¹ ^ d * a⁻¹) • fderiv ℝ k y
  rw [fderiv_fun_const_smul hcomp, fderiv_comp_smul, he, smul_smul]

private def unitMass (d : ℕ) : ℝ≥0∞ := volume (closedBall (0 : Point d) 1)

private theorem unitMass_pos (d : ℕ) : 0 < unitMass d :=
  (measure_ball_pos volume (0 : Point d) one_pos).trans_le
    (measure_mono ball_subset_closedBall)

private theorem unitMass_lt_top (d : ℕ) : unitMass d < (∞ : ℝ≥0∞) :=
  (isCompact_closedBall (0 : Point d) 1).measure_lt_top

private def unitProbability (d : ℕ) : Measure (Point d) :=
  (unitMass d)⁻¹ • volume.restrict (closedBall (0 : Point d) 1)

private instance (d : ℕ) : IsProbabilityMeasure (unitProbability d) := by
  constructor
  rw [unitProbability, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ← unitMass, ENNReal.inv_mul_cancel (unitMass_pos d).ne' (unitMass_lt_top d).ne]

omit [CompleteSpace F] in
private theorem kernel_formula {a : ℝ} (ha : 0 < a) {f : Point d → F}
    (hf : MemLp f 2 volume) (x : Point d) :
    fderiv ℝ (convolve (bump d a ha) f) x =
      (a⁻¹ * (unitMass d).toReal) •
        ∫ y, (fderiv ℝ ((bump d 1 one_pos).normed volume) y).smulRight (f (x - a • y))
          ∂unitProbability d := by
  let b := bump d a ha
  let k := b.normed (volume : Measure (Point d))
  let k₁ := (bump d 1 one_pos).normed (volume : Measure (Point d))
  let L := (lsmul ℝ ℝ (E := F)).flip
  let J := fun y => (fderiv ℝ k y).smulRight (f (x - y))
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hkc : HasCompactSupport k := b.hasCompactSupport_normed
  have hd := (hkc.hasFDerivAt_convolution_right L (hf.locallyIntegrable (by norm_num))
    (hk.of_le (by simp)) x).fderiv
  change fderiv ℝ (f ⋆[L, volume] k) x = _
  rw [hd]
  change (∫ y, (fderiv ℝ k (x - y)).smulRight (f y)) = _
  have hsub : (∫ y, (fderiv ℝ k (x - y)).smulRight (f y)) = ∫ y, J y := by
    rw [← integral_sub_left_eq_self J volume x]
    simp only [J, sub_sub_cancel]
  rw [hsub]
  have hscale := Measure.integral_comp_smul_of_nonneg volume J a (hR := ha.le)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hscale
  have hscale' : (∫ y, J y) = a ^ d • ∫ y, J (a • y) := by
    rw [hscale, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]
  change (∫ y, J y) = _
  rw [hscale']
  have he (y : Point d) : J (a • y) =
      (a⁻¹ ^ d * a⁻¹) • (fderiv ℝ k₁ y).smulRight (f (x - a • y)) := by
    dsimp [J, k, b, k₁]
    rw [scaled_bump_deriv ha]
    ext z
    simp [smul_smul, mul_comm]
  simp_rw [he, integral_smul, smul_smul]
  rw [show a ^ d * (a⁻¹ ^ d * a⁻¹) = a⁻¹ by rw [inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]]
  let p := fun y => (fderiv ℝ k₁ y).smulRight (f (x - a • y))
  change a⁻¹ • (∫ y, p y) = (a⁻¹ * (unitMass d).toReal) • ∫ y, p y ∂unitProbability d
  have hp : support p ⊆ closedBall (0 : Point d) 1 := by
    intro y hy
    by_contra hny
    have hns : y ∉ tsupport k₁ := by
      rw [(bump d 1 one_pos).tsupport_normed_eq]
      exact hny
    have hz := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ k₁)
      (fun h => hns (tsupport_fderiv_subset ℝ h))
    exact hy (by simp [p, hz])
  have hi : (∫ y in closedBall (0 : Point d) 1, p y) = ∫ y, p y := by
    rw [← integral_indicator isClosed_closedBall.measurableSet, indicator_eq_self.mpr hp]
  rw [← hi, unitProbability, integral_smul_measure,
    ENNReal.toReal_inv, smul_smul, mul_assoc,
    mul_inv_cancel₀ ((ENNReal.toReal_pos (unitMass_pos d).ne' (unitMass_lt_top d).ne).ne'),
    mul_one]

/-- Differentiating an (L^2) bump convolution once costs one inverse length. -/
public theorem fderiv_convolve_bound (d : ℕ) :
    ∃ C > 0, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {a : ℝ} (ha : 0 < a) {f : Point d → F} (_ : MemLp f 2 volume),
      LpBound 2 volume (fderiv ℝ (convolve (bump d a ha) f))
        (a⁻¹ * C * normLp 2 volume f) := by
  let k := (bump d 1 one_pos).normed (volume : Measure (Point d))
  have hks : ContDiff ℝ ∞ k := (bump d 1 one_pos).contDiff_normed
  have hkc : HasCompactSupport k := (bump d 1 one_pos).hasCompactSupport_normed
  obtain ⟨B₀, hB₀⟩ := (hkc.fderiv ℝ).exists_bound_of_continuous
    (hks.continuous_fderiv (by simp))
  let B := max B₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let D := (unitMass d).toReal
  have hD : 0 < D := ENNReal.toReal_pos (unitMass_pos d).ne' (unitMass_lt_top d).ne
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  intro F _ _ _ a ha f hf
  let ν := unitProbability d
  let g (z : Point d × Point d) :=
    (fderiv ℝ k z.2).smulRight (f (z.1 - a • z.2))
  have htrans : QuasiMeasurePreserving (fun z : Point d × Point d => z.1 - a • z.2)
      (volume.prod ν) volume := by
    have hm : MeasurePreserving (fun z : Point d × Point d => (z.1 - a • z.2, z.2))
        (volume.prod ν) (volume.prod ν) := by
      exact (measurePreserving_swap.comp (MeasurePreserving.skew_product
        (g := fun y x => x - a • y) (MeasurePreserving.id ν) (by fun_prop)
        (Filter.Eventually.of_forall fun y => (measurePreserving_sub_right volume (a • y)).map_eq))).comp
        measurePreserving_swap
    exact quasiMeasurePreserving_fst.comp hm.quasiMeasurePreserving
  have hg : AEStronglyMeasurable g (volume.prod ν) := by
    have hd : AEStronglyMeasurable (fun z : Point d × Point d => fderiv ℝ k z.2)
        (volume.prod ν) :=
      ((hks.continuous_fderiv (by simp)).comp continuous_snd).aestronglyMeasurable
    have hfm := hf.aestronglyMeasurable.comp_quasiMeasurePreserving htrans
    exact (smulRightL ℝ (Point d) F).continuous₂.comp_aestronglyMeasurable₂ hd hfm
  have hsections (y : Point d) :
      eLpNorm (fun x => g (x, y)) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
    have hfm := hf.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right volume (a • y))
    rw [← eLpNorm_translate f hf (a • y)]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((smulRightL ℝ (Point d) F (fderiv ℝ k y)).continuous.comp_aestronglyMeasurable hfm)
      (ae_of_all _ fun x => by
        change ‖(fderiv ℝ k y).smulRight (f (x - a • y))‖ ≤ B * ‖f (x - a • y)‖
        rw [norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right ((hB₀ _).trans (le_max_left _ _)) (norm_nonneg _)) 2
  have hb := average_L2 hg (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)
    (ae_of_all _ hsections)
  have he : fderiv ℝ (convolve (bump d a ha) f) =
      (a⁻¹ * D) • (fun x => ∫ y, g (x, y) ∂ν) := funext (kernel_formula ha hf)
  rw [he]
  have hmem := hb.1.const_smul (a⁻¹ * D)
  refine ⟨by simpa only [exponent, ENNReal.ofReal_ofNat] using hmem, ?_⟩
  have hn := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hb.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB.le] at hn
  simp only [toReal_eLpNorm] at hn
  simp only [normLp, exponent, ENNReal.ofReal_ofNat]
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) hD.le)]
  calc
    _ ≤ (a⁻¹ * D) * (B * lpNorm f 2 volume) :=
      mul_le_mul_of_nonneg_left hn (mul_nonneg (inv_nonneg.mpr ha.le) hD.le)
    _ = _ := by ring

end BoundaryLayers.BdrySmoothing
