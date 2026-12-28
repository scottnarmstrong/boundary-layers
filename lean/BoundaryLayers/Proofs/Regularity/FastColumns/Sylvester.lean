/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The linear solves used in the fast columns at the pole. -/

noncomputable section

open ContinuousLinearMap MeasureTheory NormedSpace Set Filter
open scoped Topology

namespace BoundaryLayers.FastColumns

variable {F Y : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

@[expose] public def sylvester (A : Y →L[ℂ] Y) (B : F →L[ℂ] F) :
    (F →L[ℂ] Y) →L[ℂ] (F →L[ℂ] Y) :=
  compL ℂ F Y Y A - (compL ℂ F F Y).flip B

public theorem sylvester_apply (A : Y →L[ℂ] Y) (B : F →L[ℂ] F) (Z : F →L[ℂ] Y) :
    sylvester A B Z = A.comp Z - Z.comp B := rfl

public theorem sylvester_solve [CompleteSpace F] [CompleteSpace Y] (A : Y →L[ℂ] Y) (B : F →L[ℂ] F) {C D d : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 < d)
    (hA : ∀ t : ℝ, 0 ≤ t → ‖exp ((-t : ℂ) • A)‖ ≤ C)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • B)‖ ≤ D * Real.exp (-d * t))
    (H : F →L[ℂ] Y) :
    ∃ Z : F →L[ℂ] Y, sylvester A B Z = H ∧ ‖Z‖ ≤ C * D / d * ‖H‖ := by
  let L := sylvester A B
  let left := fun z : ℂ => exp (z • (-A))
  let right := fun z : ℂ => exp (z • B)
  let kernel := fun z : ℂ => (left z).comp (H.comp (right z))
  let f := fun t : ℝ => kernel t
  have hleft (z : ℂ) : HasDerivAt left ((-A).comp (left z)) z :=
    hasDerivAt_exp_smul_const' (-A) z
  have hright (z : ℂ) : HasDerivAt right ((right z).comp B) z :=
    hasDerivAt_exp_smul_const B z
  have hkernel (z : ℂ) : HasDerivAt kernel (-(L (kernel z))) z := by
    convert (hleft z).clm_comp ((hasDerivAt_const z H).clm_comp (hright z)) using 1
    ext v
    simp [L, sylvester_apply, kernel, sub_eq_add_neg]
    abel
  have hder (t : ℝ) : HasDerivAt f (-(L (f t))) t := by
    convert (hkernel t).scomp t Complex.ofRealCLM.hasDerivAt using 1
    · rfl
    · rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  let M := C * D * ‖H‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖f t‖ ≤ M * Real.exp (-d * t) := by
    calc
      ‖f t‖ ≤ ‖left t‖ * (‖H‖ * ‖right t‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ C * (‖H‖ * (D * Real.exp (-d * t))) := by
        gcongr
        · simpa only [left, smul_neg, neg_smul] using hA t ht
        · exact hB t ht
      _ = M * Real.exp (-d * t) := by dsimp [M]; ring
  have hmajor : IntegrableOn (fun t : ℝ => M * Real.exp (-d * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul M
  have hbound_ae :
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖f t‖ ≤ M * Real.exp (-d * t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hbound t (le_of_lt ht)
  have hint : IntegrableOn f (Ioi 0) :=
    hmajor.mono' hcont.aestronglyMeasurable hbound_ae
  have hlim : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun t : ℝ => M * Real.exp (-d * t)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · exact (eventually_ge_atTop 0).mono fun t ht => hbound t ht
    · have hh : Tendsto (fun t : ℝ => Real.exp (-d * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hd) tendsto_id)
      simpa only [mul_zero] using hh.const_mul M
  have hz : f 0 = H := by
    ext v
    simp [f, kernel, left, right, one_apply_eq_self]
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hder t) (L.integrable_comp hint).neg hlim
  refine ⟨∫ t in Ioi 0, f t, ?_, ?_⟩
  · rw [integral_neg, L.integral_comp_comm hint, hz, zero_sub, neg_inj] at hFTC
    exact hFTC
  · calc
      ‖∫ t in Ioi 0, f t‖ ≤ ∫ t in Ioi 0, M * Real.exp (-d * t) :=
        norm_integral_le_of_norm_le hmajor hbound_ae
      _ = C * D / d * ‖H‖ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hd)]
        simp [M, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

public theorem bounded_inverse {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ Z] (L : Z →L[ℂ] Z) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w, ∃ z, L z = w ∧ ‖z‖ ≤ C * ‖w‖) :
    ∃ J : Z →L[ℂ] Z, ‖J‖ ≤ C ∧ (∀ w, L (J w) = w) ∧ ∀ z, J (L z) = z := by
  have hs : Function.Surjective L.toLinearMap := fun w => (h w).imp fun _ hw => hw.1
  have hi := LinearMap.injective_iff_surjective.mpr hs
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  change Function.Injective L at hi
  refine ⟨e.symm.toContinuousLinearMap, opNorm_le_bound _ hC ?_, e.apply_symm_apply, e.symm_apply_apply⟩
  intro w
  obtain ⟨z, hz, hnorm⟩ := h w
  have he : e.symm w = z := hi (show e (e.symm w) = L z by rw [e.apply_symm_apply, hz])
  exact he ▸ hnorm

variable {Y₁ Y₂ Y₃ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂]
  [NormedAddCommGroup Y₃] [NormedSpace ℂ Y₃]

public theorem triangular_sylvester
    (A₁ : Y₁ →L[ℂ] Y₁) (A₂ : Y₂ →L[ℂ] Y₂) (A₃ : Y₃ →L[ℂ] Y₃)
    (C₁₂ : Y₂ →L[ℂ] Y₁) (C₁₃ : Y₃ →L[ℂ] Y₁) (C₂₃ : Y₃ →L[ℂ] Y₂)
    (T : (Y₁ × Y₂ × Y₃) →L[ℂ] (Y₁ × Y₂ × Y₃)) (B : F →L[ℂ] F) {R : ℝ}
    (hR : 2 ≤ R) (hc₁₂ : ‖C₁₂‖ ≤ R) (hc₁₃ : ‖C₁₃‖ ≤ R) (hc₂₃ : ‖C₂₃‖ ≤ R)
    (hT : ∀ y, T y = (A₁ y.1 + C₁₂ y.2.1 + C₁₃ y.2.2, A₂ y.2.1 + C₂₃ y.2.2, A₃ y.2.2))
    (h₁ : ∀ H, ∃ Z, sylvester A₁ B Z = H ∧ ‖Z‖ ≤ R * ‖H‖)
    (h₂ : ∀ H, ∃ Z, sylvester A₂ B Z = H ∧ ‖Z‖ ≤ R * ‖H‖)
    (h₃ : ∀ H, ∃ Z, sylvester A₃ B Z = H ∧ ‖Z‖ ≤ R * ‖H‖)
    (H : F →L[ℂ] (Y₁ × Y₂ × Y₃)) :
    ∃ Z, sylvester T B Z = H ∧ ‖Z‖ ≤ R ^ 8 * ‖H‖ := by
  let H₁ := (fst ℂ Y₁ (Y₂ × Y₃)).comp H
  let H₂ := (fst ℂ Y₂ Y₃).comp ((snd ℂ Y₁ (Y₂ × Y₃)).comp H)
  let H₃ := (snd ℂ Y₂ Y₃).comp ((snd ℂ Y₁ (Y₂ × Y₃)).comp H)
  have hH₁ : ‖H₁‖ ≤ ‖H‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro f
    exact (norm_fst_le (H f)).trans (H.le_opNorm f)
  have hH₂ : ‖H₂‖ ≤ ‖H‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro f
    exact (norm_fst_le (H f).2).trans ((norm_snd_le (H f)).trans (H.le_opNorm f))
  have hH₃ : ‖H₃‖ ≤ ‖H‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro f
    exact (norm_snd_le (H f).2).trans ((norm_snd_le (H f)).trans (H.le_opNorm f))
  obtain ⟨Z₃, he₃, hn₃⟩ := h₃ H₃
  obtain ⟨Z₂, he₂, hn₂⟩ := h₂ (H₂ - C₂₃.comp Z₃)
  obtain ⟨Z₁, he₁, hn₁⟩ := h₁ (H₁ - C₁₂.comp Z₂ - C₁₃.comp Z₃)
  have hR₀ : 0 ≤ R := by linarith
  have n₃ : ‖Z₃‖ ≤ R * ‖H‖ := hn₃.trans (mul_le_mul_of_nonneg_left hH₃ hR₀)
  have n₂ : ‖Z₂‖ ≤ R ^ 4 * ‖H‖ := by
    calc
      _ ≤ R * (‖H‖ + R * (R * ‖H‖)) := hn₂.trans (by
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hR₀
        exact add_le_add hH₂ ((opNorm_comp_le _ _).trans (by gcongr)))
      _ = (R + R ^ 3) * ‖H‖ := by ring
      _ ≤ R ^ 4 * ‖H‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ ≤ 2 * R ^ 3 := by
            have := pow_le_pow_right₀ (show 1 ≤ R by linarith) (show 1 ≤ 3 by decide)
            nlinarith
          _ ≤ R ^ 4 := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hR (pow_nonneg hR₀ 3)]
  have n₁ : ‖Z₁‖ ≤ R ^ 8 * ‖H‖ := by
    calc
      _ ≤ R * (‖H‖ + R * (R ^ 4 * ‖H‖) + R * (R * ‖H‖)) := hn₁.trans (by
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hR₀
        exact add_le_add ((norm_sub_le _ _).trans (add_le_add hH₁
          ((opNorm_comp_le _ _).trans (by gcongr)))) ((opNorm_comp_le _ _).trans (by gcongr)))
      _ = (R + R ^ 6 + R ^ 3) * ‖H‖ := by ring
      _ ≤ R ^ 8 * ‖H‖ := by
        have hR₁ : 1 ≤ R := by linarith
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ ≤ 3 * R ^ 6 := by
            have h1 := pow_le_pow_right₀ hR₁ (show 1 ≤ 6 by decide)
            have h3 := pow_le_pow_right₀ hR₁ (show 3 ≤ 6 by decide)
            nlinarith
          _ ≤ R ^ 8 := by
            rw [show (8 : ℕ) = 6 + 2 by decide, pow_add]
            exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  refine ⟨Z₁.prod (Z₂.prod Z₃), ?_, opNorm_le_bound _ (by positivity) ?_⟩
  · have e₁ (f : F) := congrArg (fun A : F →L[ℂ] Y₁ => A f) he₁
    have e₂ (f : F) := congrArg (fun A : F →L[ℂ] Y₂ => A f) he₂
    have e₃ (f : F) := congrArg (fun A : F →L[ℂ] Y₃ => A f) he₃
    apply ContinuousLinearMap.ext
    intro f
    simp only [sylvester_apply, sub_apply, comp_apply, prod_apply, hT, Prod.mk_sub_mk]
    have h₁f := e₁ f
    have h₂f := e₂ f
    have h₃f := e₃ f
    simp only [sylvester_apply, sub_apply, comp_apply] at h₁f h₂f h₃f
    change A₁ (Z₁ f) - Z₁ (B f) = (H f).1 - C₁₂ (Z₂ f) - C₁₃ (Z₃ f) at h₁f
    change A₂ (Z₂ f) - Z₂ (B f) = (H f).2.1 - C₂₃ (Z₃ f) at h₂f
    change A₃ (Z₃ f) - Z₃ (B f) = (H f).2.2 at h₃f
    refine Prod.ext ?_ (Prod.ext ?_ h₃f)
    · change A₁ (Z₁ f) + C₁₂ (Z₂ f) + C₁₃ (Z₃ f) - Z₁ (B f) = (H f).1
      calc
        _ = (A₁ (Z₁ f) - Z₁ (B f)) + C₁₂ (Z₂ f) + C₁₃ (Z₃ f) := by abel
        _ = _ := by rw [h₁f]; abel
    · change A₂ (Z₂ f) + C₂₃ (Z₃ f) - Z₂ (B f) = (H f).2.1
      calc
        _ = (A₂ (Z₂ f) - Z₂ (B f)) + C₂₃ (Z₃ f) := by abel
        _ = _ := by rw [h₂f]; abel
  · intro f
    have hR₁ : 1 ≤ R := by linarith
    have n₂' := n₂.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hR₁ (show 4 ≤ 8 by decide)) (norm_nonneg H))
    have n₃' := n₃.trans (mul_le_mul_of_nonneg_right
      (show R ≤ R ^ 8 by simpa using pow_le_pow_right₀ hR₁ (show 1 ≤ 8 by decide)) (norm_nonneg H))
    simp only [prod_apply, Prod.norm_def, max_le_iff]
    exact ⟨(Z₁.le_opNorm f).trans (mul_le_mul_of_nonneg_right n₁ (norm_nonneg f)),
      (Z₂.le_opNorm f).trans (mul_le_mul_of_nonneg_right n₂' (norm_nonneg f)),
      (Z₃.le_opNorm f).trans (mul_le_mul_of_nonneg_right n₃' (norm_nonneg f))⟩

end BoundaryLayers.FastColumns
