/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.Principal.Polar
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Profile
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Tangent
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Cancellation of the homogeneous derivative. -/

open Set Metric Filter MeasureTheory Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private noncomputable def radialBump (x : Point D) : ℝ := SpacesNoKink.cutoff ‖x‖

private theorem radialBump_smooth : ContDiff ℝ ∞ (radialBump : Point D → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hn : Tendsto (fun x : Point D => ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : Point D))).tendsto
    exact contDiffAt_const.congr_of_eventuallyEq (SpacesNoKink.cutoff_eventually_one.comp_tendsto hn)
  · exact SpacesNoKink.cutoff.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)

private theorem radialBump_compact : HasCompactSupport (radialBump : Point D → ℝ) := by
  apply (isCompact_closedBall (0 : Point D) (1 / 4)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  exact hx (SpacesNoKink.cutoff_zero (le_of_lt (by simpa [mem_closedBall_zero_iff] using hn)))

private theorem smooth_mul_of_away {f : Point D → V} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ₀ : 0 ∉ tsupport φ) :
    ContDiff ℝ ∞ (fun x => φ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have he : (fun x => φ x • f x) =ᶠ[𝓝 0] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hφ₀] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hφ.contDiffAt.smul (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hx))

private theorem gradient_smooth_off {H : Point D → V} (hH : ContDiffOn ℝ ∞ H {0}ᶜ)
    (v : Point D) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ H x v) {0}ᶜ :=
  (hH.fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply contDiffOn_const

private theorem annular_parts {H : Point D → V} (hH : ContDiffOn ℝ ∞ H {0}ᶜ)
    {ψ : Point D → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψ₀ : 0 ∉ tsupport ψ) (v : Point D) :
    ∫ x, ψ x • fderiv ℝ H x v = -∫ x, fderiv ℝ ψ x v • H x := by
  have hdψ : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x v) :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdψ₀ : 0 ∉ tsupport (fun x => fderiv ℝ ψ x v) := by
    intro h
    exact hψ₀ (tsupport_fderiv_apply_subset ℝ v h)
  have h₁ : Integrable (fun x => fderiv ℝ ψ x v • H x) volume :=
    (smooth_mul_of_away hH hdψ hdψ₀).continuous.integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).smul_right
  have h₂ : Integrable (fun x => ψ x • fderiv ℝ H x v) volume :=
    (smooth_mul_of_away (gradient_smooth_off hH v) hψ hψ₀).continuous.integrable_of_hasCompactSupport
      hc.smul_right
  have h₃ : Integrable (fun x => ψ x • H x) volume :=
    (smooth_mul_of_away hH hψ hψ₀).continuous.integrable_of_hasCompactSupport hc.smul_right
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := ψ) (g := H)
    h₁ h₂ h₃ (fun x _ => hψ.differentiable (by simp) x)
    (fun x hx => (hH.contDiffAt (isOpen_compl_singleton.mem_nhds
      (show x ≠ 0 from fun he => hψ₀ (he ▸ hx)))).differentiableAt (by simp))

private theorem flux_integrable {H : Point D → V} (hH : ContDiffOn ℝ ∞ H {0}ᶜ)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hone : φ =ᶠ[𝓝 0] (fun _ => 1)) (v : Point D) :
    Integrable (fun x => fderiv ℝ φ x v • H x) volume := by
  have he : (fun x => fderiv ℝ φ x v) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hone.fderiv (𝕜 := ℝ)] with x hx
    simp [hx]
  exact (smooth_mul_of_away hH ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    (notMem_tsupport_iff_eventuallyEq.mpr he)).continuous.integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v).smul_right

private theorem radialBump_eventually_one :
    (radialBump : Point D → ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
  have hn : Tendsto (fun x : Point D => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : Point D))).tendsto
  exact SpacesNoKink.cutoff_eventually_one.comp_tendsto hn

private theorem flux_scale [Nontrivial (Point D)] (_hD : 1 ≤ D) {H : Point D → V}
    (hHom : ∀ (r : ℝ), 0 < r → ∀ x ≠ 0, H (r • x) = r ^ (1 - (D : ℤ)) • H x)
    (v : Point D) {R : ℝ} (hR : 0 < R) :
    ∫ x, fderiv ℝ (fun x : Point D => radialBump (R⁻¹ • x)) x v • H x =
      ∫ x, fderiv ℝ radialBump x v • H x := by
  let f : Point D → V := fun x => fderiv ℝ radialBump x v • H x
  have hder (x : Point D) : fderiv ℝ (fun x : Point D => radialBump (R⁻¹ • x)) x v =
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
      rw [hder, hx]
      change _ = (R⁻¹ * R ^ (1 - (D : ℤ))) • (fderiv ℝ radialBump (R⁻¹ • x) v • H (R⁻¹ • x))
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

private noncomputable def scalarAnnulus (r : ℝ) : ℝ :=
  SpacesNoKink.cutoff ((8 : ℝ)⁻¹ * r) - SpacesNoKink.cutoff r

private theorem scalarAnnulus_zero_small {r : ℝ} (hr : |r| ≤ 1 / 8) :
    scalarAnnulus r = 0 := by
  have h (s : ℝ) (hs : |s| ≤ 1 / 8) : SpacesNoKink.cutoff s = 1 := by
    apply SpacesNoKink.cutoff.one_of_mem_closedBall
    simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs, SpacesNoKink.cutoff] using hs
  have h8 : |(8 : ℝ)⁻¹ * r| ≤ 1 / 8 := by rw [abs_mul]; norm_num; linarith
  rw [scalarAnnulus, h _ h8, h _ hr, sub_self]

private theorem scalarAnnulus_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ scalarAnnulus r := by
  by_cases h : r ≤ 1 / 4
  · have h8 : SpacesNoKink.cutoff ((8 : ℝ)⁻¹ * r) = 1 := by
      apply SpacesNoKink.cutoff.one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      change (8 : ℝ)⁻¹ * r ≤ 1 / 8
      linarith
    rw [scalarAnnulus, h8, sub_nonneg]
    exact SpacesNoKink.cutoff.le_one
  · rw [scalarAnnulus, SpacesNoKink.cutoff_zero (le_of_not_ge h), sub_zero]
    exact SpacesNoKink.cutoff.nonneg

private theorem annulus_radial_factor_pos (hD : 1 ≤ D) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ (D - 1) * (scalarAnnulus r * (r ^ D)⁻¹) := by
  let g (r : ℝ) := if 0 < r then scalarAnnulus r / r else 0
  have hcg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds hx] with y hy
      exact (ite_eq_right (not_lt_of_ge (le_of_lt hy))).symm
    · subst x
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
      have hh : |y| < 1 / 8 := by simpa [Real.dist_eq] using hy
      simp [g, scalarAnnulus_zero_small hh.le]
    · have hcont : Continuous scalarAnnulus :=
        (SpacesNoKink.cutoff.continuous.comp (continuous_const.mul continuous_id)).sub
          SpacesNoKink.cutoff.continuous
      refine (hcont.continuousAt.div continuousAt_id hx.ne').congr ?_
      filter_upwards [lt_mem_nhds hx] with y hy
      exact (ite_eq_left hy).symm
  have hcompact : HasCompactSupport g := by
    apply (isCompact_Icc (a := (0 : ℝ)) (b := 2)).of_isClosed_subset (isClosed_tsupport g)
    apply closure_minimal _ isClosed_Icc
    intro r hr
    by_cases hr₀ : 0 < r
    · refine ⟨hr₀.le, ?_⟩
      by_contra! hr₂
      exact hr (by simp [g, hr₀, scalarAnnulus,
        SpacesNoKink.cutoff_zero (show 1 / 4 ≤ (8 : ℝ)⁻¹ * r by linarith),
        SpacesNoKink.cutoff_zero (show 1 / 4 ≤ r by linarith)])
    · exact (hr (ite_eq_right hr₀)).elim
  have hgpos : 0 ≤ g := fun r => by
    by_cases hr : 0 < r
    · exact (show g r = scalarAnnulus r / r from ite_eq_left hr) ▸ div_nonneg (scalarAnnulus_nonneg hr.le) hr.le
    · simp [g, hr]
  have hgone : g (1 / 2 : ℝ) ≠ 0 := by
    have h := SpacesNoKink.cutoff.one_of_mem_closedBall (x := (8 : ℝ)⁻¹ * (1 / 2))
      (by norm_num [SpacesNoKink.cutoff, mem_closedBall, Real.dist_eq])
    have hh : scalarAnnulus (1 / 2) = 1 := by
      rw [scalarAnnulus, h, SpacesNoKink.cutoff_zero (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2), sub_zero]
    norm_num [g, hh]
  have hint : 0 < ∫ r, g r := hcg.integral_pos_of_hasCompactSupport_nonneg_nonzero hcompact hgpos hgone
  rw [← integral_indicator measurableSet_Ioi]
  convert hint using 2
  funext r
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    change _ = if 0 < r then _ else _
    rw [ite_eq_left hr, show r ^ D = r ^ (D - 1) * r by rw [← pow_succ]; congr 1; omega]
    field_simp
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
    exact (ite_eq_right hr).symm

/-- Vanishing of the spherical mean of a derivative of critical homogeneity. -/
theorem derivative_mean_zero [Nontrivial (Point D)] (hD : 1 ≤ D)
    {H : Point D → V} (hH : ContDiffOn ℝ ∞ H {0}ᶜ)
    (hHom : ∀ (r : ℝ), 0 < r → ∀ x ≠ 0, H (r • x) = r ^ (1 - (D : ℤ)) • H x)
    (v : Point D) (Θ : Point D → V)
    (hΘ : ∀ x ≠ 0, fderiv ℝ H x v = criticalKernel 0 Θ x) :
    ∫ σ : sphere (0 : Point D) 1, Θ σ ∂(volume : Measure (Point D)).toSphere = 0 := by
  let ψ (x : Point D) := radialBump ((8 : ℝ)⁻¹ • x) - radialBump x
  have hψ : ContDiff ℝ ∞ ψ :=
    (radialBump_smooth.comp (contDiff_id.const_smul _)).sub radialBump_smooth
  have hc : HasCompactSupport ψ :=
    (radialBump_compact.comp_smul (by norm_num : (8 : ℝ)⁻¹ ≠ 0)).sub radialBump_compact
  have hψeq (x : Point D) : ψ x = scalarAnnulus ‖x‖ := by
    simp [ψ, radialBump, scalarAnnulus, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (8 : ℝ)⁻¹)]
  have hψ₀ : (0 : Point D) ∉ tsupport ψ := by
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [ball_mem_nhds (0 : Point D) (by norm_num : (0 : ℝ) < 1 / 8)] with x hx
    exact (hψeq x).trans (scalarAnnulus_zero_small (by simpa [abs_of_nonneg (norm_nonneg x)] using
        (mem_ball_zero_iff.mp hx).le))
  have hparts := annular_parts hH hψ hc hψ₀ v
  have h₁ : Integrable (fun x => fderiv ℝ (fun x : Point D => radialBump ((8 : ℝ)⁻¹ • x)) x v • H x) volume := by
    have he : Tendsto (fun x : Point D => (8 : ℝ)⁻¹ • x) (𝓝 0) (𝓝 0) := by
      have hh : Continuous (fun x : Point D => (8 : ℝ)⁻¹ • x) := by fun_prop
      simpa only [smul_zero] using (hh.continuousAt (x := (0 : Point D))).tendsto
    let f : Point D → ℝ := fun x => radialBump ((8 : ℝ)⁻¹ • x)
    have hs : ContDiff ℝ ∞ f := radialBump_smooth.comp (contDiff_id.const_smul _)
    have hc' : HasCompactSupport f := radialBump_compact.comp_smul (by norm_num : (8 : ℝ)⁻¹ ≠ 0)
    have heq : f =ᶠ[𝓝 0] (fun _ => 1) := radialBump_eventually_one.comp_tendsto he
    exact flux_integrable hH hs hc' heq v
  have h₂ : Integrable (fun x => fderiv ℝ radialBump x v • H x) volume := by
    exact flux_integrable hH radialBump_smooth radialBump_compact radialBump_eventually_one v
  have hder x : fderiv ℝ ψ x v =
      fderiv ℝ (fun x : Point D => radialBump ((8 : ℝ)⁻¹ • x)) x v - fderiv ℝ radialBump x v := by
    have hs : ContDiff ℝ ∞ (fun x : Point D => radialBump ((8 : ℝ)⁻¹ • x)) :=
      radialBump_smooth.comp (contDiff_id.const_smul _)
    unfold ψ
    rw [fderiv_fun_sub (hs.differentiable (by simp) x)
      (radialBump_smooth.differentiable (by simp) x), sub_apply]
  simp_rw [hder, sub_smul] at hparts
  rw [integral_sub h₁ h₂, flux_scale hD hHom v (by norm_num : 0 < (8 : ℝ)), sub_self, neg_zero] at hparts
  have he : ∫ x, ψ x • fderiv ℝ H x v =
      ∫ x : Point D, (scalarAnnulus ‖x‖ * (‖x‖ ^ D)⁻¹) • Θ (‖x‖⁻¹ • x) := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0 : Point D)] with x hx
    rw [hψeq, hΘ x hx, criticalKernel, sub_zero, smul_smul]
  rw [he, polar_separated (fun r => scalarAnnulus r * (r ^ D)⁻¹) Θ] at hparts
  exact (smul_eq_zero.mp hparts).resolve_left (annulus_radial_factor_pos hD).ne'

/-- Differentiating a positively one-homogeneous function gives the radial power
determined by the order of differentiation. -/
theorem homogeneous_derivative {a : Point D} {T : Point D → V}
    (hHom : ∀ s > (0 : ℝ), ∀ x, T (a + s • x) = s • T (a + x))
    (hT : ContDiffOn ℝ ∞ T {a}ᶜ) (j : ℕ) {x : Point D} (hx : x ≠ a) :
    iteratedFDeriv ℝ j T x =
      ‖x - a‖ ^ (1 - (j : ℤ)) •
        iteratedFDeriv ℝ j T (a + ‖x - a‖⁻¹ • (x - a)) := by
  let r := ‖x - a‖
  let u := r⁻¹ • (x - a)
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hu : a + r • u = x := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  -- Restrict smoothness to the two points where the scalar composition is differentiated.
  have he : (fun y => T (a + r • y)) = fun y => r • T (a + y) := funext (hHom r hr)
  ext v
  have h := SpacesNoKink.affine_derivative_eval T j a u r hr.ne' v
  have hua : a + u ≠ a := by
    intro hh
    have : u = 0 := add_left_cancel (hh.trans (add_zero a).symm)
    exact hx (by simpa [this] using hu.symm)
  have hs : ContDiffAt ℝ ∞ (fun y => T (a + y)) u :=
    (hT.contDiffAt (isOpen_compl_singleton.mem_nhds hua)).comp u
      (contDiffAt_const.add contDiffAt_id)
  rw [hu, he, iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)), iteratedFDeriv_comp_add_left,
    smul_apply] at h
  calc
    _ = (r ^ j)⁻¹ • (r ^ j • iteratedFDeriv ℝ j T x v) := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
    _ = _ := by
      rw [← h, smul_smul, zpow_sub₀ hr.ne', zpow_one, zpow_natCast, div_eq_mul_inv,
        mul_comm r, smul_apply]

end BoundaryLayers.Principal
