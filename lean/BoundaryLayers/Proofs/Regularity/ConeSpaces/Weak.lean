/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The weak derivatives of one cone: through order `D` there is no contribution from the center. -/

public section

open MeasureTheory Set Module Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

namespace ConeSpaces

variable {D : ℕ} {W : Type*} [NormedAddCommGroup W]

/-- A function supported in the unit ball around `a` with a singularity of order below the dimension is
integrable. -/
private theorem integrable_of_singular (hD : 1 ≤ D) (a : EuclideanSpace ℝ (Fin D)) (k : ℕ) (hk : k < D)
    (C : ℝ) (G : EuclideanSpace ℝ (Fin D) → W) (hG : AEStronglyMeasurable G volume)
    (hnear : ∀ x, x ≠ a → ‖x - a‖ ≤ 1 → ‖G x‖ ≤ C * ‖x - a‖ ^ (-(k : ℝ)))
    (hfar : ∀ x, 1 < ‖x - a‖ → G x = 0) : Integrable G volume := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hmeas : AEStronglyMeasurable (fun x => G (x + a)) volume :=
    hG.comp_measurePreserving (measurePreserving_add_right volume a)
  have hbound : ∀ᵐ x : EuclideanSpace ℝ (Fin D), ‖(closedBall (0 : EuclideanSpace ℝ (Fin D)) 1).indicator
      (fun x => G (x + a)) x‖ ≤ max C 0 * ‖x‖ ^ (-(k : ℝ)) := by
    filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin D))] with x hx
    have h0 : (0 : ℝ) ≤ ‖x‖ ^ (-(k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin D)) 1
    · rw [indicator_of_mem hx1]
      have := hnear (x + a) (by simpa using hx) (by simpa using hx1)
      rw [add_sub_cancel_right] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · rw [indicator_of_notMem hx1, norm_zero]
      exact mul_nonneg (le_max_right _ _) h0
  have hloc : LocallyIntegrable ((closedBall (0 : EuclideanSpace ℝ (Fin D)) 1).indicator
      (fun x => G (x + a))) volume :=
    locallyIntegrable_of_norm_le_rpow (by rw [finrank_euclideanSpace_fin]; exact hD)
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hk) hbound
      (hmeas.indicator measurableSet_closedBall)
  have hint : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin D)) 1).indicator
      (fun x => G (x + a))) volume := by
    have := (hloc.integrableOn_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) 1))
    rw [IntegrableOn] at this
    have h2 := (integrable_indicator_iff (μ := volume) measurableSet_closedBall).2 this
    rwa [indicator_indicator, inter_self] at h2
  have heq : (closedBall (0 : EuclideanSpace ℝ (Fin D)) 1).indicator (fun x => G (x + a)) =
      fun x => G (x + a) := by
    funext x
    by_cases hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin D)) 1
    · rw [indicator_of_mem hx1]
    · rw [indicator_of_notMem hx1, hfar]
      simpa using hx1
  rw [heq] at hint
  simpa [sub_add_cancel] using hint.comp_sub_right a

/-- Integration by parts for a function which is smooth off one point, with an integrable derivative and
`|g| / |x - a|` integrable: there is no term at the point. -/
private theorem integral_parts_puncture [NormedSpace ℝ W] (hD : 1 ≤ D) (a v : EuclideanSpace ℝ (Fin D))
    (g : EuclideanSpace ℝ (Fin D) → W) (hg : ∀ x, x ≠ a → DifferentiableAt ℝ g x)
    (hgi : Integrable g volume) (hdg : Integrable (fun x => fderiv ℝ g x v) volume)
    (hsing : Integrable (fun x => ‖x - a‖⁻¹ * ‖g x‖) volume)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x v • g x = -∫ x, φ x • fderiv ℝ g x v := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let η : ContDiffBump (0 : EuclideanSpace ℝ (Fin D)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη : ContDiff ℝ ∞ (η : EuclideanSpace ℝ (Fin D) → ℝ) := η.contDiff
  have hηd : Continuous (fderiv ℝ (η : EuclideanSpace ℝ (Fin D) → ℝ)) :=
    hη.continuous_fderiv (by simp)
  have hηc : HasCompactSupport (fderiv ℝ (η : EuclideanSpace ℝ (Fin D) → ℝ)) :=
    η.hasCompactSupport.fderiv ℝ
  obtain ⟨L, hL⟩ := hηc.exists_bound_of_continuous hηd
  have hφd : Continuous (fun x => fderiv ℝ φ x v) := hφ.continuous_fderiv_apply (by simp) |>.comp
    (continuous_id.prodMk continuous_const)
  have hφdc : HasCompactSupport (fun x => fderiv ℝ φ x v) := hφc.fderiv_apply ℝ v
  obtain ⟨M₀, hM₀⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨M₁, hM₁⟩ := hφdc.exists_bound_of_continuous hφd
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ a)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- the cutoffs
  set s : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hs
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hslim : Tendsto s atTop (𝓝 0) := by
    simpa [hs, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set χ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n x => 1 - η ((s n)⁻¹ • (x - a)) with hχ
  have hχs : ∀ n, ContDiff ℝ ∞ (χ n) := fun n =>
    contDiff_const.sub (hη.comp ((contDiff_id.sub contDiff_const).const_smul _))
  have hχ1 : ∀ n x, ‖χ n x‖ ≤ 1 := by
    intro n x
    have h1 := η.nonneg (x := (s n)⁻¹ • (x - a))
    have h2 := η.le_one (x := (s n)⁻¹ • (x - a))
    rw [hχ, Real.norm_eq_abs, abs_le]
    constructor <;> dsimp only <;> linarith
  have hnorm : ∀ n x, ‖(s n)⁻¹ • (x - a)‖ = ‖x - a‖ / s n := by
    intro n x
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs0 n).le), inv_mul_eq_div]
  have hχ0 : ∀ n x, ‖x - a‖ < s n → χ n x = 0 := by
    intro n x hx
    have : η ((s n)⁻¹ • (x - a)) = 1 := by
      refine η.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, hnorm]
      exact (div_le_one (hs0 n)).2 hx.le
    simp [hχ, this]
  have hχev : ∀ x, x ≠ a → ∀ᶠ n in atTop, 2 * s n < ‖x - a‖ := by
    intro x hx
    have h0 : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have := (hslim.const_mul 2)
    rw [mul_zero] at this
    exact this.eventually_lt_const h0
  have hχfar : ∀ n x, 2 * s n < ‖x - a‖ → χ n x = 1 := by
    intro n x hx
    have : η ((s n)⁻¹ • (x - a)) = 0 := by
      refine η.zero_of_le_dist ?_
      rw [dist_zero_right, hnorm]
      exact ((lt_div_iff₀ (hs0 n)).2 hx).le
    simp [hχ, this]
  -- the derivative of the cutoff
  have hχd : ∀ n x, fderiv ℝ (χ n) x v =
      -((s n)⁻¹ * fderiv ℝ (η : EuclideanSpace ℝ (Fin D) → ℝ) ((s n)⁻¹ • (x - a)) v) := by
    intro n x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) => (s n)⁻¹ • (y - a))
        ((s n)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) x :=
      ((hasFDerivAt_id x).sub_const a).fun_const_smul _
    have h2 : HasFDerivAt (η : EuclideanSpace ℝ (Fin D) → ℝ)
        (fderiv ℝ (η : EuclideanSpace ℝ (Fin D) → ℝ) ((s n)⁻¹ • (x - a))) ((s n)⁻¹ • (x - a)) :=
      (hη.differentiable (by simp) _).hasFDerivAt
    have h3 : HasFDerivAt (χ n) (-((fderiv ℝ (η : EuclideanSpace ℝ (Fin D) → ℝ) ((s n)⁻¹ • (x - a))).comp
        ((s n)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))))) x :=
      (h2.comp x h1).const_sub 1
    rw [h3.fderiv]
    simp
  have hχdfar : ∀ n x, 2 * s n < ‖x - a‖ → fderiv ℝ (χ n) x v = 0 := by
    intro n x hx
    have : χ n =ᶠ[𝓝 x] fun _ => 1 := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin D) | 2 * s n < ‖y - a‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [hopen.mem_nhds hx] with y hy using hχfar n y hy
    rw [this.fderiv_eq]
    simp
  have hχdb : ∀ n x, x ≠ a → ‖fderiv ℝ (χ n) x v‖ ≤ 2 * L * ‖v‖ * ‖x - a‖⁻¹ := by
    intro n x hx
    have h0 : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    rcases lt_or_ge (2 * s n) ‖x - a‖ with h | h
    · rw [hχdfar n x h, norm_zero]
      positivity
    · have h1 : (s n)⁻¹ ≤ 2 * ‖x - a‖⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hs0 n) h0]
        linarith
      rw [hχd, norm_neg, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (hs0 n).le)]
      calc (s n)⁻¹ * ‖fderiv ℝ (η : EuclideanSpace ℝ (Fin D) → ℝ) ((s n)⁻¹ • (x - a)) v‖
          ≤ (2 * ‖x - a‖⁻¹) * (L * ‖v‖) := by
            gcongr
            exact ContinuousLinearMap.le_of_opNorm_le _ (hL _) _
        _ = 2 * L * ‖v‖ * ‖x - a‖⁻¹ := by ring
  -- the identity with the cutoff
  set A : ℕ → EuclideanSpace ℝ (Fin D) → W := fun n x => (χ n x * φ x) • fderiv ℝ g x v with hA
  set B : ℕ → EuclideanSpace ℝ (Fin D) → W := fun n x => (χ n x * fderiv ℝ φ x v) • g x with hB
  set E : ℕ → EuclideanSpace ℝ (Fin D) → W := fun n x => (φ x * fderiv ℝ (χ n) x v) • g x with hE
  have hAm : ∀ n, AEStronglyMeasurable (A n) volume := fun n =>
    ((hχs n).continuous.mul hφ.continuous).aestronglyMeasurable.smul hdg.aestronglyMeasurable
  have hBm : ∀ n, AEStronglyMeasurable (B n) volume := fun n =>
    ((hχs n).continuous.mul hφd).aestronglyMeasurable.smul hgi.aestronglyMeasurable
  have hEm : ∀ n, AEStronglyMeasurable (E n) volume := fun n => by
    have : Continuous (fun x => fderiv ℝ (χ n) x v) :=
      ((hχs n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hφ.continuous.mul this).aestronglyMeasurable.smul hgi.aestronglyMeasurable
  have hAb : ∀ n, ∀ᵐ x, ‖A n x‖ ≤ M₀ * ‖fderiv ℝ g x v‖ := by
    intro n
    refine Eventually.of_forall fun x => ?_
    rw [hA]
    dsimp only
    rw [norm_smul, norm_mul]
    gcongr
    calc ‖χ n x‖ * ‖φ x‖ ≤ 1 * M₀ := by gcongr; exacts [hχ1 n x, hM₀ x]
      _ = M₀ := one_mul _
  have hBb : ∀ n, ∀ᵐ x, ‖B n x‖ ≤ M₁ * ‖g x‖ := by
    intro n
    refine Eventually.of_forall fun x => ?_
    rw [hB]
    dsimp only
    rw [norm_smul, norm_mul]
    gcongr
    calc ‖χ n x‖ * ‖fderiv ℝ φ x v‖ ≤ 1 * M₁ := by gcongr; exacts [hχ1 n x, hM₁ x]
      _ = M₁ := one_mul _
  have hEb : ∀ n, ∀ᵐ x, ‖E n x‖ ≤ M₀ * (2 * L * ‖v‖) * (‖x - a‖⁻¹ * ‖g x‖) := by
    intro n
    filter_upwards [Measure.ae_ne volume a] with x hx
    rw [hE]
    dsimp only
    rw [norm_smul, norm_mul]
    calc ‖φ x‖ * ‖fderiv ℝ (χ n) x v‖ * ‖g x‖
        ≤ M₀ * (2 * L * ‖v‖ * ‖x - a‖⁻¹) * ‖g x‖ := by
          gcongr
          exacts [hM₀ x, hχdb n x hx]
      _ = M₀ * (2 * L * ‖v‖) * (‖x - a‖⁻¹ * ‖g x‖) := by ring
  have hAi : ∀ n, Integrable (A n) volume := fun n => (hdg.norm.const_mul M₀).mono' (hAm n) (hAb n)
  have hBi : ∀ n, Integrable (B n) volume := fun n => (hgi.norm.const_mul M₁).mono' (hBm n) (hBb n)
  have hEi : ∀ n, Integrable (E n) volume := fun n => (hsing.const_mul _).mono' (hEm n) (hEb n)
  have hid : ∀ n, ∫ x, A n x = -((∫ x, B n x) + ∫ x, E n x) := by
    intro n
    set ψ : EuclideanSpace ℝ (Fin D) → ℝ := fun x => χ n x * φ x with hψ
    have hψd : ∀ x, fderiv ℝ ψ x v = χ n x * fderiv ℝ φ x v + φ x * fderiv ℝ (χ n) x v := by
      intro x
      rw [hψ, fderiv_fun_mul ((hχs n).differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      simp
    have hsum : (fun x => fderiv ℝ ψ x v • g x) = fun x => B n x + E n x := by
      funext x
      rw [hψd, add_smul]
    have hsupp : ∀ x ∈ tsupport ψ, x ≠ a := by
      intro x hx hxa
      subst hxa
      have : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [ball_mem_nhds x (hs0 n)] with y hy
        rw [mem_ball_iff_norm] at hy
        simp [hψ, hχ0 n y hy]
      exact notMem_tsupport_iff_eventuallyEq.2 this hx
    have h1 : Integrable (fun x => fderiv ℝ ψ x v • g x) volume := by
      rw [hsum]
      exact (hBi n).add (hEi n)
    have h2 : Integrable (fun x => ψ x • fderiv ℝ g x v) volume := hAi n
    have h3 : Integrable (fun x => ψ x • g x) volume := by
      refine (hgi.norm.const_mul M₀).mono'
        (((hχs n).continuous.mul hφ.continuous).aestronglyMeasurable.smul hgi.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, hψ]
      dsimp only
      rw [norm_mul]
      gcongr
      calc ‖χ n x‖ * ‖φ x‖ ≤ 1 * M₀ := by gcongr; exacts [hχ1 n x, hM₀ x]
        _ = M₀ := one_mul _
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := volume)
      (f := ψ) (g := g) (v := v) h1 h2 h3
      (fun x _ => ((hχs n).differentiable (by simp) x).mul (hφ.differentiable (by simp) x))
      (fun x hx => hg x (hsupp x hx))
    rw [hsum, integral_add (hBi n) (hEi n)] at hibp
    exact hibp
  -- the limit
  have hAlim : Tendsto (fun n => ∫ x, A n x) atTop (𝓝 (∫ x, φ x • fderiv ℝ g x v)) := by
    refine tendsto_integral_of_dominated_convergence _ hAm (hdg.norm.const_mul M₀) hAb ?_
    filter_upwards [Measure.ae_ne volume a] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχev x hx] with n hn
    simp [hA, hχfar n x hn]
  have hBlim : Tendsto (fun n => ∫ x, B n x) atTop (𝓝 (∫ x, fderiv ℝ φ x v • g x)) := by
    refine tendsto_integral_of_dominated_convergence _ hBm (hgi.norm.const_mul M₁) hBb ?_
    filter_upwards [Measure.ae_ne volume a] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχev x hx] with n hn
    simp [hB, hχfar n x hn]
  have hElim : Tendsto (fun n => ∫ x, E n x) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : W)) _ hEm
      (hsing.const_mul (M₀ * (2 * L * ‖v‖))) hEb (by
        filter_upwards [Measure.ae_ne volume a] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχev x hx] with n hn
        simp [hE, hχdfar n x hn])
    simpa using h
  have hlim := (hBlim.add hElim).neg
  rw [add_zero] at hlim
  have := tendsto_nhds_unique (hAlim.congr hid) hlim
  rw [this, neg_neg]

end ConeSpaces

open ConeSpaces in
/-- The weak derivatives of one cone, from the bounds for the derivatives off the center. -/
theorem RegConeWeak.of_inputs (h : RegConeDerivatives.Stmt) : RegConeWeak.Stmt := by
  intro D j hD hj V _ _ _ a b B hB
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hjD : j < D := by omega
  set f : EuclideanSpace ℝ (Fin D) → V := cone a B with hf
  obtain ⟨C₀, _, H₀⟩ := h D j hD
  obtain ⟨C₁, _, H₁⟩ := h D (j + 1) hD
  obtain ⟨hsm, hb₀, _⟩ := H₀ V a b B hB
  obtain ⟨_, hb₁, _⟩ := H₁ V a b B hB
  -- the cone vanishes outside of the unit ball
  have hf0 : ∀ x, 1 ≤ ‖x - a‖ → f x = 0 := by
    intro x hx
    have h0 : ‖x - a‖ ≠ 0 := (lt_of_lt_of_le one_pos hx).ne'
    have hmem : (‖x - a‖, ‖x - a‖⁻¹ • (x - a)) ∈ polarDomain (EuclideanSpace ℝ (Fin D)) := by
      refine ⟨lt_of_lt_of_le one_pos hx, ?_⟩
      have : ‖‖x - a‖⁻¹ • (x - a)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
      exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
    rw [hf, cone, hB.2.2 _ hmem hx, smul_zero]
  have hfar : ∀ m x, 1 < ‖x - a‖ → iteratedFDeriv ℝ m f x = 0 := by
    intro m x hx
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin D) | 1 < ‖y - a‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hf0 y (le_of_lt hy)
    rw [(this.iteratedFDeriv ℝ m).eq_of_nhds]
    simp
  -- measurability
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (iteratedFDeriv ℝ m f) volume := by
    intro m
    have hc : ContinuousOn (iteratedFDeriv ℝ m f) {a}ᶜ := by
      refine (hsm.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        isOpen_compl_singleton.uniqueDiffOn).congr fun x hx => ?_
      exact (iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton hx).symm
    have := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton a).compl
    rwa [restrict_compl_singleton] at this
  -- the bounds near the center
  set S₀ : ℝ := C₀ * (∑ i ∈ Finset.range (j + 1), b i) with hS₀
  set S₁ : ℝ := C₁ * (∑ i ∈ Finset.range (j + 1 + 1), b i) with hS₁
  have hpow : ∀ x : EuclideanSpace ℝ (Fin D), ‖x - a‖ ^ (-(j : ℤ)) = ‖x - a‖ ^ (-(j : ℝ)) := by
    intro x
    rw [← Real.rpow_intCast]
    norm_num
  have hn₁ : ∀ x, x ≠ a → ‖iteratedFDeriv ℝ (j + 1) f x‖ ≤ S₁ * ‖x - a‖ ^ (-(j : ℝ)) := by
    intro x hx
    have := hb₁ x hx
    have he : (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) := by push_cast; ring
    rwa [he, hpow] at this
  have hn₀ : ∀ x, x ≠ a → ‖x - a‖⁻¹ * ‖iteratedFDeriv ℝ j f x‖ ≤ S₀ * ‖x - a‖ ^ (-(j : ℝ)) := by
    intro x hx
    have h0 : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
    calc ‖x - a‖⁻¹ * ‖iteratedFDeriv ℝ j f x‖ ≤ ‖x - a‖⁻¹ * (S₀ * ‖x - a‖ ^ (1 - (j : ℤ))) :=
          mul_le_mul_of_nonneg_left (hb₀ x hx) (inv_nonneg.2 (norm_nonneg _))
      _ = S₀ * ‖x - a‖ ^ (-(j : ℝ)) := by
          rw [← hpow, show (1 : ℤ) - j = 1 + -(j : ℤ) by ring, zpow_add₀ h0, zpow_one]
          field_simp
  have hsing : Integrable (fun x => ‖x - a‖⁻¹ * ‖iteratedFDeriv ℝ j f x‖) volume := by
    refine integrable_of_singular hD a j hjD S₀ _
      (((continuous_id.sub continuous_const).norm.measurable.inv.aestronglyMeasurable).mul (hmeas j).norm)
      (fun x hx _ => ?_) (fun x hx => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))]
      exact hn₀ x hx
    · rw [hfar j x hx, norm_zero, mul_zero]
  have hint₀ : Integrable (iteratedFDeriv ℝ j f) volume := by
    refine integrable_of_singular hD a j hjD S₀ _ (hmeas j) (fun x hx hx1 => ?_) (hfar j)
    have h0 : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    refine le_trans ?_ (hn₀ x hx)
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ h0).2 hx1)
  have hint₁ : Integrable (iteratedFDeriv ℝ (j + 1) f) volume :=
    integrable_of_singular hD a j hjD S₁ _ (hmeas (j + 1)) (fun x hx _ => hn₁ x hx) (hfar (j + 1))
  refine ⟨hint₁, fun φ v hφ hφc => ?_⟩
  have hdiff : ∀ x, x ≠ a → DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x := by
    intro x hx
    have hat : ContDiffAt ℝ ∞ f x := hsm.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
    exact hat.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)
  have hdint : Integrable (fun x => fderiv ℝ (iteratedFDeriv ℝ j f) x v) volume := by
    refine (hint₁.norm.mul_const ‖v‖).mono' ?_ (Eventually.of_forall fun x => ?_)
    · rw [fderiv_iteratedFDeriv]
      exact (ContinuousLinearMap.apply ℝ (ContinuousMultilinearMap ℝ
        (fun _ : Fin j => EuclideanSpace ℝ (Fin D)) V) v).continuous.comp_aestronglyMeasurable
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => EuclideanSpace ℝ (Fin D))
          V).continuous.comp_aestronglyMeasurable (hmeas (j + 1)))
    · refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      rw [norm_fderiv_iteratedFDeriv]
  exact integral_parts_puncture hD a v _ hdiff hint₀ hdint hsing φ hφ hφc

end BoundaryLayers
