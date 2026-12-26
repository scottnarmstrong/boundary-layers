/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.ClassicalFourierPlancherelAndAnnulus.FourierL1L2
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §5: Fourier translation and the depth annuli. -/

open MeasureTheory Set
open scoped ENNReal FourierTransform

noncomputable section

namespace BoundaryLayers

private def depthChar (u t : ℝ) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * t * u) * Complex.I)

private theorem depthChar_norm (u t : ℝ) : ‖depthChar u t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem depthChar_continuous (u : ℝ) : Continuous (depthChar u) := by
  unfold depthChar
  fun_prop

private theorem depthChar_add (u v t : ℝ) :
    depthChar (u + v) t = depthChar u t * depthChar v t := by
  unfold depthChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem depthChar_lower (R t : ℝ) (hR : 0 < R)
    (ht : R ≤ |t| ∧ |t| < 2 * R) :
    Real.sqrt 2 ≤ ‖depthChar (4 * R)⁻¹ t - 1‖ := by
  let x := -2 * Real.pi * t * (4 * R)⁻¹
  have hx : |x| = Real.pi * |t| / (2 * R) := by
    dsimp [x]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < (4 * R)⁻¹)]
    field_simp; ring
  have hlo : Real.pi / 2 ≤ |x| := by
    rw [hx, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le]
  have hhi : |x| ≤ Real.pi + Real.pi / 2 := by
    rw [hx, div_le_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left ht.2 Real.pi_pos,
      mul_pos Real.pi_pos hR]
  have hcos : Real.cos x ≤ 0 := by
    rw [← Real.cos_abs x]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi
  have hz : ‖depthChar (4 * R)⁻¹ t‖ ^ 2 = 1 := by
    rw [depthChar_norm]
    norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at hz
  have hre : (depthChar (4 * R)⁻¹ t).re ≤ 0 := by
    change (Complex.exp (↑x * Complex.I)).re ≤ 0
    rw [Complex.exp_ofReal_mul_I_re]
    exact hcos
  have hsq : 2 ≤ ‖depthChar (4 * R)⁻¹ t - 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg 2, norm_nonneg (depthChar (4 * R)⁻¹ t - 1)]


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem depthMultiplier_mem (E : ℝ → H) (h₁ : Integrable E)
    (h₂ : MemLp E 2 volume) (u : ℝ) :
    Integrable (fun t => (depthChar u t - 1) • E t) ∧
      MemLp (fun t => (depthChar u t - 1) • E t) 2 volume := by
  have hm : Continuous (fun t => depthChar u t - 1) :=
    (depthChar_continuous u).sub continuous_const
  have hb : ∀ t, ‖depthChar u t - 1‖ ≤ 2 := by
    intro t
    calc
      _ ≤ ‖depthChar u t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [depthChar_norm, norm_one]; norm_num
  refine ⟨h₁.bdd_smul 2 hm.aestronglyMeasurable (Filter.Eventually.of_forall hb), ?_⟩
  apply h₂.of_le_mul (c := 2) (hm.aestronglyMeasurable.smul h₂.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun t => by
    change ‖(depthChar u t - 1) • E t‖ ≤ 2 * ‖E t‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

omit [CompleteSpace H] in
private theorem depthMultiplier_fourier (E : ℝ → H) (h₁ : Integrable E) (u : ℝ) :
    𝓕 (fun t => (depthChar u t - 1) • E t) =
      fun τ => (𝓕 E) (τ + u) - (𝓕 E) τ := by
  have hi (v : ℝ) : Integrable (fun t => depthChar v t • E t) :=
    h₁.bdd_smul 1 (depthChar_continuous v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (depthChar_norm v t).le)
  funext τ
  simp only [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t, depthChar τ t • (depthChar u t - 1) • E t) =
    (∫ t, depthChar (τ + u) t • E t) - ∫ t, depthChar τ t • E t
  rw [← integral_sub (hi (τ + u)) (hi τ)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change depthChar τ t • (depthChar u t - 1) • E t =
      depthChar (τ + u) t • E t - depthChar τ t • E t
    rw [depthChar_add, sub_smul, one_smul, smul_sub, mul_smul]

private theorem depthAnnulus_volume (R : ℝ) (hR : 0 < R) :
    volume {t : ℝ | R ≤ |t| ∧ |t| < 2 * R} = ENNReal.ofReal (2 * R) := by
  have heq : {t : ℝ | R ≤ |t| ∧ |t| < 2 * R} =
      Ioc (-2 * R) (-R) ∪ Ico R (2 * R) := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exfalso
          linarith [h.2]
        · exact h
    · rw [abs_of_neg ht]
      constructor
      · intro h
        exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
      · rintro (h | h)
        · exact ⟨by linarith [h.2], by linarith [h.1]⟩
        · exfalso
          linarith [h.1]
  have hdis : Disjoint (Ioc (-2 * R) (-R)) (Ico R (2 * R)) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_le_of_gt (show -R < R by linarith)) (ht'.1.trans ht.2)
  rw [heq, measure_union hdis measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem depthAnnulus_cauchy (F : ℝ → H) (hF : MemLp F 2 volume)
    (R : ℝ) (hR : 0 < R) :
    (∫ t in {t : ℝ | R ≤ |t| ∧ |t| < 2 * R}, ‖F t‖) ≤
      Real.sqrt (2 * R) * normLp 2 volume F := by
  let s := {t : ℝ | R ≤ |t| ∧ |t| < 2 * R}
  let μ := volume.restrict s
  have hvol : μ univ = ENNReal.ofReal (2 * R) := by
    rw [Measure.restrict_apply_univ, depthAnnulus_volume R hR]
  have : IsFiniteMeasure μ := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hFm : MemLp F 2 μ := hF.mono_measure Measure.restrict_le_self
  have hp : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hp
    (Filter.Eventually.of_forall fun t : ℝ => norm_nonneg (F t))
    (Filter.Eventually.of_forall fun _ : ℝ => zero_le_one)
    (by simpa using hFm.norm) (by simpa using hone)
  have hconst : (∫ _ : ℝ, (1 : ℝ) ∂μ) = 2 * R := by
    simp [integral_const, Measure.real_def, hvol, hR.le]
  have hsquare : Integrable (fun t => ‖F t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hle : (∫ t, ‖F t‖ ^ 2 ∂μ) ≤ ∫ t, ‖F t‖ ^ 2 :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsquare
  have hnorm : normLp 2 volume F = Real.sqrt (∫ t, ‖F t‖ ^ 2) := by
    rw [normLp, show exponent 2 = 2 by norm_num [exponent],
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
    norm_num [Real.sqrt_eq_rpow, Real.rpow_two, one_div]
  simp only [mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow, one_pow] at h
  rw [hconst] at h
  rw [hnorm, mul_comm (Real.sqrt (2 * R))]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _))

/-- NOTE §5. Annular depth mass from a Fourier translation increment. -/
public theorem PhaseDepthAnnulus.proof : PhaseDepthAnnulus.Stmt := by
  refine ⟨1, by norm_num, ?_⟩
  intro H _ _ _ E h₁ h₂ R hR
  dsimp only
  let u := (4 * R)⁻¹
  let F := fun t => (depthChar u t - 1) • E t
  let s := {t : ℝ | R ≤ |t| ∧ |t| < 2 * R}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  obtain ⟨hF₁, hF₂⟩ := depthMultiplier_mem E h₁ h₂ u
  have hlow : Real.sqrt 2 * (∫ t in s, ‖E t‖) ≤ ∫ t in s, ‖F t‖ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (h₁.norm.const_mul _).integrableOn hF₁.norm.integrableOn
    filter_upwards [ae_restrict_mem hs] with t ht
    change Real.sqrt 2 * ‖E t‖ ≤ ‖F t‖
    rw [show F t = (depthChar u t - 1) • E t from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right (depthChar_lower R t hR ht) (norm_nonneg _)
  have h := hlow.trans (depthAnnulus_cauchy F hF₂ R hR)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc] at h
  have hbound := le_of_mul_le_mul_left h (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
  rw [← (PhaseFourierL1L2.proof F hF₁ hF₂).2, depthMultiplier_fourier E h₁ u] at hbound
  simpa only [one_mul] using hbound

end BoundaryLayers
