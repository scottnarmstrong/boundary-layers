/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.Principal.Flux
import all BoundaryLayers.Proofs.Regularity.Principal.Polar
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Profile
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak

/-! The point-mass pairing. -/

open Set Metric Filter MeasureTheory Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def dilatedBump (r : ℝ) (x : Point D) : ℝ :=
  radialBump (r⁻¹ • x)

private theorem dilated_smooth (r : ℝ) : ContDiff ℝ ∞ (dilatedBump (D := D) r) :=
  radialBump_smooth.comp (contDiff_id.const_smul _)

private theorem dilated_one (r : ℝ) : dilatedBump (D := D) r =ᶠ[𝓝 0] fun _ => 1 := by
  have hh : Continuous (fun x : Point D => r⁻¹ • x) := by fun_prop
  have he : Tendsto (fun x : Point D => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (hh.continuousAt (x := (0 : Point D))).tendsto
  exact radialBump_eventually_one.comp_tendsto he

private theorem dilated_vanish {x : Point D} (hx : x ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), dilatedBump r x = 0 := by
  have hlim : Tendsto (fun r : ℝ => r / 4) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_div] using
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const 4
  have hx' := norm_pos_iff.mpr hx
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const hx'] with r (hr : 0 < r) h
  apply SpacesNoKink.cutoff_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
  apply (le_div_iff₀ hr).mpr
  linarith

private theorem flux_scale_weighted [Nontrivial (Point D)] {H : Point D → V}
    (hHom : ∀ (r : ℝ), 0 < r → ∀ x ≠ 0, H (r • x) = r ^ (1 - (D : ℤ)) • H x)
    (v : Point D) (φ : Point D → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ x, (φ x * fderiv ℝ (dilatedBump R) x v) • H x =
      ∫ x, φ (R • x) • (fderiv ℝ radialBump x v • H x) := by
  let f : Point D → V := fun x => φ (R • x) • (fderiv ℝ radialBump x v • H x)
  have hder (x : Point D) : fderiv ℝ (dilatedBump R) x v =
      R⁻¹ * fderiv ℝ radialBump (R⁻¹ • x) v := by
    have hh := ((radialBump_smooth.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)).fderiv
    change fderiv ℝ (radialBump ∘ fun x : Point D => R⁻¹ • x) x v = _
    rw [hh]
    simp [smul_eq_mul]
  have hxe : ∀ᵐ x : Point D ∂volume, H x = R ^ (1 - (D : ℤ)) • H (R⁻¹ • x) := by
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    have hh := hHom R hR (R⁻¹ • x) (smul_ne_zero (inv_ne_zero hR.ne') hx)
    rwa [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at hh
  calc
    _ = ∫ x, (R⁻¹ * R ^ (1 - (D : ℤ))) • f (R⁻¹ • x) := by
      apply integral_congr_ae
      filter_upwards [hxe] with x hx
      dsimp only [f]
      rw [hder, hx, smul_smul R R⁻¹, mul_inv_cancel₀ hR.ne', one_smul]
      simp only [smul_smul]
      congr 1
      ring
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume f hR.le,
        finrank_euclideanSpace_fin, smul_smul]
      have he : R⁻¹ * R ^ (1 - (D : ℤ)) * R ^ D = 1 := by
        rw [zpow_sub₀ hR.ne', zpow_one, zpow_natCast]
        field_simp
      rw [he, one_smul]

private theorem flux_weighted_limit [Nontrivial (Point D)] {H : Point D → V}
    (hH : ContDiffOn ℝ ∞ H {0}ᶜ)
    (hHom : ∀ (r : ℝ), 0 < r → ∀ x ≠ 0, H (r • x) = r ^ (1 - (D : ℤ)) • H x)
    (v : Point D) {φ : Point D → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun r => ∫ x, (φ x * fderiv ℝ (dilatedBump r) x v) • H x) (𝓝[>] 0)
      (𝓝 (φ 0 • ∫ x, fderiv ℝ radialBump x v • H x)) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ
  let g : Point D → V := fun x => fderiv ℝ radialBump x v • H x
  have hg := flux_integrable hH radialBump_smooth radialBump_compact radialBump_eventually_one v
  have hh : Tendsto (fun r : ℝ => ∫ x, φ (r • x) • g x) (𝓝[>] 0)
      (𝓝 (∫ x, φ 0 • g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖g x‖)
    · exact Eventually.of_forall fun r =>
        (hφ.comp (continuous_id.const_smul r)).aestronglyMeasurable.smul hg.aestronglyMeasurable
    · exact Eventually.of_forall fun r => Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · exact hg.norm.const_mul M
    · exact Eventually.of_forall fun x => by
        have hx : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
          have hc' : Continuous (fun r : ℝ => r • x) := by fun_prop
          simpa only [zero_smul] using hc'.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        exact (hφ.continuousAt.tendsto.comp hx).smul tendsto_const_nhds
  rw [integral_smul] at hh
  exact hh.congr' ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono
    fun r hr => (flux_scale_weighted hHom v φ hr).symm)

private theorem cutoff_integral_limit [Nontrivial (Point D)] {g : Point D → V}
    (hg : Integrable g volume) :
    Tendsto (fun r => ∫ x, (1 - dilatedBump r x) • g x) (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
  · exact Eventually.of_forall fun r =>
      (continuous_const.sub (dilated_smooth r).continuous).aestronglyMeasurable.smul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun r => Eventually.of_forall fun x => by
      have h₁ : 0 ≤ dilatedBump r x := SpacesNoKink.cutoff.nonneg
      have h₂ : dilatedBump r x ≤ 1 := SpacesNoKink.cutoff.le_one
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h₂)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · exact hg.norm
  · filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [dilated_vanish hx] with r hr
    simp [hr]

/-- Integration by parts at the critical order for a test that vanishes at the center. -/
theorem parts_vanishing_test [Nontrivial (Point D)] {H : Point D → V}
    (hH : ContDiffOn ℝ ∞ H {0}ᶜ) (hHi : LocallyIntegrable H volume)
    (hHom : ∀ (r : ℝ), 0 < r → ∀ x ≠ 0, H (r • x) = r ^ (1 - (D : ℤ)) • H x)
    (v : Point D) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hφ₀ : φ 0 = 0)
    (hKi : Integrable (fun x => φ x • fderiv ℝ H x v) volume) :
    ∫ x, φ x • fderiv ℝ H x v = -∫ x, fderiv ℝ φ x v • H x := by
  have hdφ : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x v) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hHi' : Integrable (fun x => fderiv ℝ φ x v • H x) volume :=
    hHi.integrable_smul_left_of_hasCompactSupport hdφ.continuous (hc.fderiv_apply ℝ v)
  let A r := ∫ x, (1 - dilatedBump r x) • (φ x • fderiv ℝ H x v)
  let B r := ∫ x, (1 - dilatedBump r x) • (fderiv ℝ φ x v • H x)
  let C r := ∫ x, (φ x * fderiv ℝ (dilatedBump r) x v) • H x
  have hA := cutoff_integral_limit hKi
  have hB := cutoff_integral_limit hHi'
  have hC := flux_weighted_limit hH hHom v hφ.continuous hc
  rw [hφ₀, zero_smul] at hC
  have hp (r : ℝ) : A r = -(B r - C r) := by
    let χ (x : Point D) := 1 - dilatedBump r x
    let ψ (x : Point D) := χ x * φ x
    have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (dilated_smooth r)
    have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
    have hψc : HasCompactSupport ψ := hc.mul_left
    have hψ₀ : 0 ∉ tsupport ψ := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [dilated_one (D := D) r] with x hx
      simp [ψ, χ, hx]
    have hB' : Integrable (fun x => (1 - dilatedBump r x) • (fderiv ℝ φ x v • H x)) volume := by
      apply hHi'.bdd_smul 1 (continuous_const.sub (dilated_smooth r).continuous).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        change ‖1 - SpacesNoKink.cutoff ‖r⁻¹ • x‖‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr SpacesNoKink.cutoff.le_one)]
        exact sub_le_self _ SpacesNoKink.cutoff.nonneg
    have hci : Integrable (fun x => fderiv ℝ (dilatedBump r) x v • H x) volume := by
      by_cases hr : r = 0
      · subst r
        have he : dilatedBump (D := D) 0 = fun _ => radialBump (0 : Point D) := by
          funext x
          simp [dilatedBump]
        rw [he]
        simp
      · exact flux_integrable hH (dilated_smooth r) (radialBump_compact.comp_smul (inv_ne_zero hr))
          (dilated_one r) v
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
    have hC' : Integrable (fun x => (φ x * fderiv ℝ (dilatedBump r) x v) • H x) volume := by
      simp_rw [← smul_smul]
      exact hci.bdd_smul M hφ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
    have he x : fderiv ℝ ψ x v =
        χ x * fderiv ℝ φ x v - φ x * fderiv ℝ (dilatedBump r) x v := by
      unfold ψ
      rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      have hd : HasFDerivAt χ (0 - fderiv ℝ (dilatedBump r) x) x :=
        (hasFDerivAt_const (1 : ℝ) x).sub ((dilated_smooth r).differentiable (by simp) x).hasFDerivAt
      rw [hd.fderiv, zero_sub]
      simp [sub_eq_add_neg]
    have hh := annular_parts hH hψ hψc hψ₀ v
    simp_rw [he, sub_smul] at hh
    simp_rw [← smul_smul] at hh
    have hi := integral_sub hB' (show Integrable
      (fun x => φ x • (fderiv ℝ (dilatedBump r) x v • H x)) volume from by simpa only [smul_smul] using hC')
    simpa only [A, B, C, ψ, χ, smul_smul] using hh.trans (congrArg Neg.neg hi)
  have ht := (hB.sub hC).neg
  rw [sub_zero] at ht
  exact tendsto_nhds_unique hA (ht.congr (fun r => (hp r).symm))

/-- The critical derivative separates into a hard principal value and a point mass. -/
theorem homogeneous_parts [Nontrivial (Point D)] (hD : 1 ≤ D) {H : Point D → V}
    (hH : ContDiffOn ℝ ∞ H {0}ᶜ) (hHi : LocallyIntegrable H volume)
    (hHom : ∀ (r : ℝ), 0 < r → ∀ x ≠ 0, H (r • x) = r ^ (1 - (D : ℤ)) • H x)
    (v : Point D) {Θ : Point D → V} (hΘ : ContinuousOn Θ (sphere 0 1))
    (hker : ∀ x ≠ 0, fderiv ℝ H x v = criticalKernel 0 Θ x)
    {S : ℝ} (hS₀ : 0 ≤ S) (hS : ∀ u, ‖u‖ = 1 → ‖Θ u‖ ≤ S)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {M : ℝ} (hM : 0 ≤ M) (hLip : ∀ x y, ‖φ x - φ y‖ ≤ M * ‖x - y‖) :
    ∃ p : V, Tendsto (fun ε : ℝ => ∫ x in {x | ε < ‖x‖}, φ x • criticalKernel 0 Θ x)
        (𝓝[>] 0) (𝓝 p) ∧
      ‖p‖ ≤ S * (M * (∫ x, SpacesNoKink.nearKernel (0 : Point D) (D - 1) 1 x) + ∫ x, ‖φ x‖) ∧
      -(∫ x, fderiv ℝ φ x v • H x) = p + φ 0 • (-(∫ x, fderiv ℝ radialBump x v • H x)) := by
  have hmean := derivative_mean_zero hD hH hHom v Θ hker
  obtain ⟨p, hplim, hpb, hp, hPi⟩ :=
    critical_pairing_limit hD 0 hΘ hmean hS₀ hS hφ.continuous hc hM hLip
  let χ (x : Point D) := (closedBall (0 : Point D) 1).indicator (fun _ => (1 : ℝ)) x
  let K := criticalKernel 0 Θ
  let ψ x := φ x - φ 0 * radialBump x
  let E x := (χ x - radialBump x) • K x
  have hψ : ContDiff ℝ ∞ ψ := hφ.sub (contDiff_const.mul radialBump_smooth)
  have hψc : HasCompactSupport ψ := hc.sub radialBump_compact.mul_left
  have hB0 : radialBump (0 : Point D) = 1 := radialBump_eventually_one.eq_of_nhds
  have hψ₀ : ψ 0 = 0 := by simp [ψ, hB0]
  have hezero (x : Point D) (hx : ‖x‖ ≤ 1 / 8) : E x = 0 := by
    have hχ : χ x = 1 := indicator_of_mem (mem_closedBall_zero_iff.mpr (hx.trans (by norm_num))) _
    have hB : radialBump x = 1 := by
      apply SpacesNoKink.cutoff.one_of_mem_closedBall
      simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs, SpacesNoKink.cutoff,
        abs_of_nonneg (norm_nonneg x)] using hx
    simp [E, hχ, hB]
  have hefar (x : Point D) (hx : x ∉ closedBall (0 : Point D) 1) : E x = 0 := by
    have hr : 1 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    have hχ : χ x = 0 := indicator_of_notMem hx _
    simp [E, hχ, radialBump, SpacesNoKink.cutoff_zero (by linarith : 1 / 4 ≤ ‖x‖)]
  have hEi : Integrable E volume := by
    let B := S * ((1 / 8 : ℝ) ^ D)⁻¹
    have hi : Integrable ((closedBall (0 : Point D) 1).indicator fun _ => B) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne)
    have hχm : AEStronglyMeasurable χ volume :=
      aestronglyMeasurable_const.indicator measurableSet_closedBall
    apply hi.mono' ((hχm.sub radialBump_smooth.continuous.aestronglyMeasurable).smul
      (kernel_measurable 0 hΘ))
    exact Eventually.of_forall fun x => by
      change ‖E x‖ ≤ (closedBall (0 : Point D) 1).indicator (fun _ => B) x
      by_cases hx : x ∈ closedBall (0 : Point D) 1
      · rw [indicator_of_mem hx]
        rcases le_or_gt ‖x‖ (1 / 8) with hr | hr
        · rw [hezero x hr, norm_zero]
          positivity
        · have hn : x ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hr)
          have hb : χ x = 1 := indicator_of_mem hx _
          have hrB : ‖K x‖ ≤ B := by
            apply (kernel_norm 0 hS hn).trans
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ (pow_pos (by norm_num) D) (pow_le_pow_left₀ (by norm_num) hr.le _)) hS₀
          change ‖(χ x - radialBump x) • K x‖ ≤ B
          rw [hb, norm_smul, Real.norm_eq_abs, show radialBump x = SpacesNoKink.cutoff ‖x‖ from rfl,
              abs_of_nonneg (sub_nonneg.mpr SpacesNoKink.cutoff.le_one)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ SpacesNoKink.cutoff.nonneg)).trans hrB
      · rw [indicator_of_notMem hx, hefar x hx, norm_zero]
  have hE₀ : ∫ x, E x = 0 := by
    let ζ := (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ))
    have hζ (x : Point D) : χ x = ζ ‖x‖ := by
      change (closedBall (0 : Point D) 1).indicator (fun _ => (1 : ℝ)) x =
        (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) ‖x‖
      simp [indicator, mem_Iic]
    have he : E = fun x => (ζ ‖x‖ - SpacesNoKink.cutoff ‖x‖) • (‖x‖ ^ D)⁻¹ • Θ (‖x‖⁻¹ • x) := by
      funext x
      change (χ x - SpacesNoKink.cutoff ‖x‖) • K x = _
      rw [hζ]
      simp [K, criticalKernel]
    have hsub := setIntegral_eq_integral_of_forall_compl_eq_zero (f := E) (μ := volume)
      (fun x hx => hezero x (le_of_not_gt hx))
    rw [← hsub, he]
    exact radial_truncation_zero Θ hmean (fun r => ζ r - SpacesNoKink.cutoff r) (1 / 8)
  have hsplit : (fun x => ψ x • K x) =
      fun x => (φ x - (closedBall (0 : Point D) 1).indicator (fun _ => φ 0) x) • K x + φ 0 • E x := by
    funext x
    have hχ : (closedBall (0 : Point D) 1).indicator (fun _ => φ 0) x = φ 0 * χ x := by
      by_cases hx : x ∈ closedBall (0 : Point D) 1 <;> simp [χ, hx]
    rw [hχ]
    simp only [ψ, E, smul_smul, smul_sub, sub_smul]
    abel
  have hKi : Integrable (fun x => ψ x • fderiv ℝ H x v) volume := by
    have H' : Integrable (fun x => (φ x - (closedBall 0 1).indicator (fun _ => φ 0) x) • K x +
        φ 0 • E x) volume := hPi.add (hEi.smul (φ 0))
    rw [← hsplit] at H'
    exact H'.congr ((Measure.ae_ne volume (0 : Point D)).mono fun x hx =>
      congrArg (fun y => ψ x • y) (hker x hx).symm)
  have hh := parts_vanishing_test hH hHi hHom v hψ hψc hψ₀ hKi
  have hleft : (∫ x, ψ x • fderiv ℝ H x v) = p := by
    calc
      _ = ∫ x, ψ x • K x := integral_congr_ae ((Measure.ae_ne volume (0 : Point D)).mono
        fun x hx => by change ψ x • fderiv ℝ H x v = ψ x • K x; rw [hker x hx])
      _ = (∫ x, (φ x - (closedBall (0 : Point D) 1).indicator (fun _ => φ 0) x) • K x) +
          φ 0 • ∫ x, E x := by
        rw [hsplit]
        have he := integral_add hPi (hEi.smul (φ 0))
        change (∫ x, (φ x - (closedBall 0 1).indicator (fun _ => φ 0) x) • K x + φ 0 • E x) = _ at he
        rw [he]
        change _ + (∫ x, φ 0 • E x) = _
        rw [integral_smul]
      _ = p := by rw [hE₀, smul_zero, add_zero, hp]
  rw [hleft] at hh
  have hf : Integrable (fun x => fderiv ℝ φ x v • H x) volume :=
    hHi.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have hb := flux_integrable hH radialBump_smooth radialBump_compact radialBump_eventually_one v
  have hdf x : fderiv ℝ ψ x v = fderiv ℝ φ x v - φ 0 * fderiv ℝ radialBump x v := by
    unfold ψ
    rw [fderiv_fun_sub (hφ.differentiable (by simp) x)
      ((contDiff_const.mul radialBump_smooth).differentiable (by simp) x), sub_apply]
    simp [fderiv_const_mul (radialBump_smooth.differentiable (by simp) x)]
  have hh' : p = -((∫ x, fderiv ℝ φ x v • H x) -
      φ 0 • ∫ x, fderiv ℝ radialBump x v • H x) := by
    calc
      p = -(∫ x, (fderiv ℝ φ x v • H x) - φ 0 • (fderiv ℝ radialBump x v • H x)) := by
        rw [hh]
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change fderiv ℝ ψ x v • H x = _
          dsimp only
          rw [hdf, sub_smul, smul_smul]
      _ = _ := by
        have he := integral_sub hf (hb.smul (φ 0))
        change (∫ x, (fderiv ℝ φ x v • H x) - φ 0 • (fderiv ℝ radialBump x v • H x)) = _ at he
        rw [he]
        change -(_ - ∫ x, φ 0 • (fderiv ℝ radialBump x v • H x)) = _
        rw [integral_smul]
  refine ⟨p, ?_, hpb, ?_⟩
  · simpa only [sub_zero] using hplim
  · rw [hh', smul_neg]
    abel

end BoundaryLayers.Principal
