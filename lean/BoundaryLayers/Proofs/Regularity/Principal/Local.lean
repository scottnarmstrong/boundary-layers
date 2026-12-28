/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Weak
import all BoundaryLayers.Proofs.Regularity.ConeSpaces.Weak
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Local integrability and integration by parts for the remainder. -/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

open SpacesNoKink ConeSpaces

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem locallyIntegrable_of_kernel (hD : 1 ≤ D) (a : Point D) {k : ℕ} (hk : k < D)
    {N : ℝ} (hN : 0 ≤ N) {f : Point D → V} (hm : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ N * ‖x - a‖ ^ (-(k : ℝ))) :
    LocallyIntegrable f volume := by
  have hi := (nearKernel_integrable hD hk a one_pos).const_mul N
  have hh : LocallyIntegrable (fun x => N * nearKernel a k 1 x + N) volume :=
    hi.locallyIntegrable.add (locallyIntegrable_const N)
  apply hh.mono hm
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hN (nearKernel_nonneg _ _ _ _)) hN)]
  calc
    _ ≤ N * ‖x - a‖ ^ (-(k : ℝ)) := hx
    _ ≤ N * (nearKernel a k 1 x + (1 : ℝ) ^ (-(k : ℝ))) :=
      mul_le_mul_of_nonneg_left (kernel_le_near_add a k one_pos x) hN
    _ = _ := by rw [Real.one_rpow, mul_add, mul_one]

omit [NormedSpace ℝ V] in
theorem measurable_off_point [Nontrivial (Point D)] (a : Point D) {f : Point D → V}
    (hf : ContinuousOn f {a}ᶜ) : AEStronglyMeasurable f volume := by
  have h := hf.aestronglyMeasurable (μ := volume) (measurableSet_singleton a).compl
  rwa [restrict_compl_singleton] at h

theorem local_parts_puncture [CompleteSpace V] (hD : 1 ≤ D) (a v : Point D)
    (g : Point D → V) (hg : ∀ x ≠ a, DifferentiableAt ℝ g x)
    (hgi : LocallyIntegrable g volume) (hdg : LocallyIntegrable (fun x => fderiv ℝ g x v) volume)
    (hsing : LocallyIntegrable (fun x => ‖x - a‖⁻¹ * ‖g x‖) volume)
    (φ : Point D → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x v • g x = -∫ x, φ x • fderiv ℝ g x v := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨R, hR⟩ := hφc.exists_bound_of_continuousOn (continuous_norm : Continuous fun x : Point D => ‖x‖).continuousOn
  let r := |R| + 1
  let χ : ContDiffBump (0 : Point D) := ⟨r, r + 1, by positivity, by linarith⟩
  let G x := χ x • g x
  have hc : ContDiff ℝ ∞ (χ : Point D → ℝ) := χ.contDiff
  have hloc (x) (hx : x ∈ tsupport φ) : G =ᶠ[𝓝 x] g := by
    have hball : x ∈ ball (0 : Point D) χ.rIn := by
      rw [mem_ball, dist_zero_right]
      exact (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hR x hx :
        ‖x‖ ≤ R).trans_lt (by dsimp [χ, r]; linarith [le_abs_self R])
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hball] with y hy
    simp [G, hy]
  have hGi : Integrable G volume :=
    hgi.integrable_smul_left_of_hasCompactSupport χ.continuous χ.hasCompactSupport
  have hGd x (hx : x ≠ a) : HasFDerivAt G
      (χ x • fderiv ℝ g x + (fderiv ℝ (χ : Point D → ℝ) x).smulRight (g x)) x :=
    (hc.differentiable (by simp) x).hasFDerivAt.smul (hg x hx).hasFDerivAt
  have hGdi : Integrable (fun x => fderiv ℝ G x v) volume := by
    have hdc : Continuous (fun x => fderiv ℝ (χ : Point D → ℝ) x v) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 := hdg.integrable_smul_left_of_hasCompactSupport χ.continuous χ.hasCompactSupport
    have h2 := hgi.integrable_smul_left_of_hasCompactSupport hdc (χ.hasCompactSupport.fderiv_apply ℝ v)
    refine (h1.add h2).congr ?_
    filter_upwards [Measure.ae_ne volume a] with x hx
    rw [(hGd x hx).fderiv]
    rfl
  have hGsi : Integrable (fun x => ‖x - a‖⁻¹ * ‖G x‖) volume := by
    have hh := hsing.integrable_smul_left_of_hasCompactSupport χ.continuous χ.hasCompactSupport
    refine hh.congr (Eventually.of_forall fun x => ?_)
    change χ x * (‖x - a‖⁻¹ * ‖g x‖) = ‖x - a‖⁻¹ * ‖G x‖
    dsimp only [G]
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg, mul_left_comm]
  have h := integral_parts_puncture hD a v G (fun x hx => (hGd x hx).differentiableAt)
    hGi hGdi hGsi φ hφ hφc
  have he1 : ∫ x, fderiv ℝ φ x v • G x = ∫ x, fderiv ℝ φ x v • g x := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · change fderiv ℝ φ x v • G x = _
      rw [(hloc x hx).eq_of_nhds]
    · have hnx : x ∉ tsupport (fun y => fderiv ℝ φ y v) :=
        fun hy => hx (tsupport_fderiv_apply_subset ℝ v hy)
      simp only [image_eq_zero_of_notMem_tsupport hnx, zero_smul]
  have he2 : ∫ x, φ x • fderiv ℝ G x v = ∫ x, φ x • fderiv ℝ g x v := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · change φ x • fderiv ℝ G x v = _
      rw [(hloc x hx).fderiv_eq]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rwa [he1, he2] at h

end BoundaryLayers.Principal
