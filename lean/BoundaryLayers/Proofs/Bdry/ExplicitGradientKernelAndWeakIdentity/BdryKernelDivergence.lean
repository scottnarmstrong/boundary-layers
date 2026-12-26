/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Potential
import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.BdryKernelBounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Polar normalization and distributional divergence, PROOF §5.2. Compare the positive Laplacian
convention in SLN L1993–2001. -/

open MeasureTheory Set Metric
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private theorem ray_integral (f : Point d → ℝ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (w : sphere (0 : Point d) 1) :
    (∫ t in Ioi (0 : ℝ), fderiv ℝ f (t • (w : Point d)) w) = -f 0 := by
  have hw : ‖(w : Point d)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  let g : ℝ → ℝ := fun t => f (t • (w : Point d))
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.smul contDiff_const)
  obtain ⟨R, _, hR⟩ := hc.isBounded.exists_pos_norm_lt
  have hcg : HasCompactSupport g := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : ℝ) R) isClosed_closedBall
    intro t ht
    change f (t • (w : Point d)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    apply ht
    simpa [mem_closedBall_zero_iff, norm_smul, hw] using (hR _ hm).le
  have hd (t : ℝ) : deriv g t = fderiv ℝ f (t • (w : Point d)) w := by
    simpa only [g, Function.comp_def, id_eq, one_smul] using
      ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (w : Point d))).deriv
  simpa only [hd, g, zero_smul] using hcg.integral_Ioi_deriv_eq hg 0

private theorem pairing_integrable (hd : 2 ≤ d) {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => fderiv ℝ f x (bdryLaplaceGradient x)) := by
  obtain ⟨_, _, hk, _, _⟩ := BdryKernelBounds.proof d hd
  have hK : LocallyIntegrable (fun x : Point d => ‖bdryLaplaceGradient x‖) volume :=
    fun x => (hk x).norm
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  refine (hK.integrable_smul_left_of_hasCompactSupport hDf.norm
    (hc.fderiv (𝕜 := ℝ)).norm).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (Continuous.clm_apply continuous_fst continuous_snd).measurable.comp
      (hDf.measurable.prodMk bdryKernel_measurable)
  · exact Filter.Eventually.of_forall fun x => ContinuousLinearMap.le_opNorm _ _

private theorem polar_pairing (hd : 2 ≤ d) (f : Point d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x (bdryLaplaceGradient x)) = -f 0 := by
  let μ : Measure (Point d) := volume
  let I := fun x => fderiv ℝ f x (bdryLaplaceGradient x)
  let S := sphere (0 : Point d) 1
  let P := fun p : S × Ioi (0 : ℝ) => I (p.2.val • p.1.val)
  let c : ℝ := ((d : ℝ) * μ.real (ball 0 1))⁻¹
  have hdim : Module.finrank ℝ (Point d) = d := by simp [Point]
  have : Nontrivial (Point d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hI : Integrable I μ := pairing_integrable hd hf hc
  let e := (homeomorphUnitSphereProd (Point d)).toMeasurableEquiv
  have he : MeasurePreserving e (μ.comap Subtype.val)
      (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    change MeasurePreserving (homeomorphUnitSphereProd (Point d)) (μ.comap Subtype.val) _
    simpa only [hdim] using μ.measurePreserving_homeomorphUnitSphereProd
  have hIsub : Integrable (fun x : ({0}ᶜ : Set (Point d)) => I x.val)
      (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hI.integrableOn
  have hPeq (p : S × Ioi (0 : ℝ)) : I (e.symm p).val = P p := by
    change I ((homeomorphUnitSphereProd (Point d)).symm p).val = P p
    rw [homeomorphUnitSphereProd_symm_apply_coe]
  have hP : Integrable P (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← show ((fun x : ({0}ᶜ : Set (Point d)) => I x.val) ∘ e.symm) = P
      from funext hPeq]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hIsub
  have hchange : (∫ x, I x ∂μ) = ∫ p, P p ∂μ.toSphere.prod (Measure.volumeIoiPow (d - 1)) := by
    calc
      _ = ∫ x : ({0}ᶜ : Set (Point d)), I x.val ∂(μ.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl I, restrict_compl_singleton]
      _ = _ := by
        symm
        simpa only [hPeq] using
          he.symm.integral_comp e.symm.measurableEmbedding
            (fun x : ({0}ᶜ : Set (Point d)) => I x.val)
  have hrad (w : S) :
      (∫ t, P (w, t) ∂Measure.volumeIoiPow (d - 1)) = c * (-f 0) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal]
    change (∫ t : Ioi (0 : ℝ), ((t.val ^ (d - 1)).toNNReal • I (t.val • w.val))
      ∂((volume : Measure ℝ).comap Subtype.val)) = _
    rw [integral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => (t ^ (d - 1)).toNNReal • I (t • w.val)),
      ← ray_integral f (hf.of_le (by simp)) hc w, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hw : ‖(w : Point d)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have hexp : ((d - 1 : ℕ) : ℝ) - (d : ℝ) + 1 = 0 := by
      rw [Nat.cast_sub (by omega)]
      ring
    have hcancel : t ^ (d - 1) * t ^ (-(d : ℝ)) * t = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht', ← Real.rpow_add_one ht'.ne']
      convert Real.rpow_zero t using 2
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht'.le _)]
    change t ^ (d - 1) * fderiv ℝ f (t • (w : Point d))
      ((c * ‖t • (w : Point d)‖ ^ (-(d : ℝ))) • (t • (w : Point d))) = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht', hw, mul_one,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (c * fderiv ℝ f (t • (w : Point d)) w) * hcancel
  rw [hchange, integral_prod _ hP]
  simp only [hrad, integral_const, smul_eq_mul]
  rw [μ.toSphere_real_apply_univ, hdim]
  change ((d : ℝ) * μ.real (ball 0 1)) * (c * -f 0) = -f 0
  dsimp only [c]
  have hmass : 0 < (d : ℝ) * μ.real (ball (0 : Point d) 1) :=
    mul_pos (by exact_mod_cast (show 0 < d by omega))
      (ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)
  rw [← mul_assoc, mul_inv_cancel₀ hmass.ne', one_mul]

/-- The explicit kernel has distributional divergence equal to the positive Dirac mass. -/
public theorem BdryKernelDivergence.proof : BdryKernelDivergence.Stmt := by
  intro d hd f hf hc
  exact ⟨pairing_integrable hd hf hc, polar_pairing hd f hf hc⟩

end BoundaryLayers
