/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Energy
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Data.FormulaBoundsAndExistence.InputSizes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Cutoff retaining the bottom trace. Finite projected energy (AKMP L819–824, SZ17 L589–605)
permits truncation with full bottom trace. The cutoff and depth estimates use
BoundaryLayers/Proofs/Lift/VariationalTests/VariationalTests.lean. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
private abbrev CArg (d : ℕ) := Point d × ℝ
private instance : SFinite (torus d) := by unfold torus; infer_instance

private theorem depth_ae : ∀ᵐ z : CArg d ∂cylinderMeasure d, 0 < z.2 := by
  rw [cylinderMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
private theorem cylinder_measurable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : CArg d → E} (hf : SmoothNear (cylinder d) f) :
    AEStronglyMeasurable f (cylinderMeasure d) := by
  rw [cylinderMeasure, torus, Measure.prod_restrict]
  have hc : ContinuousOn f (cell d ×ˢ Ioi (0 : ℝ)) :=
    fun z hz => (TailAux.nearAt hf (z := z) hz.2.le).continuousAt.continuousWithinAt
  exact hc.aestronglyMeasurable ((cell_measurable d).prod measurableSet_Ioi)
private theorem vertical_fderiv (n : Point d) (hn : ‖n‖ = 1)
    (v : LiftFunction d m) (z : CArg d) :
    fderiv ℝ v z (0, 1) = -(∑ i, n i • liftDeriv n i v z) := by
  have h := congrArg (fderiv ℝ v z) (sum_liftDirection n n)
  simp only [map_sum, map_smul, liftDirection_basis] at h
  have he : liftDirection n n = ((0, -1) : CArg d) := by
    simp [liftDirection, project, hn]
  rw [he, show ((0, -1) : CArg d) = -((0, 1) : CArg d) by simp, map_neg] at h
  simpa only [liftDeriv, neg_neg] using congrArg Neg.neg h.symm

private theorem deriv_mem {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    (i : Fin d) : MemLp (liftDeriv n i v) 2 (cylinderMeasure d) :=
  (hv.2.2 i 0).congr_norm (cylinder_measurable (TailAux.nearDirection hv.1 _))
    (ae_of_all _ fun _ => norm_iteratedFDeriv_zero)

private theorem slice_sq_integrable {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun θ => ‖v (θ,t)‖ ^ 2) (torus d) := by
  obtain ⟨K, hK, hc⟩ := dataCellCompact d
  exact (((sliceSmooth hv ht).continuous.norm.pow 2).continuousOn.integrableOn_compact hK).mono_set hc

private theorem point_depth_bound {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (θ : Point d) {S t : ℝ} (hS : 0 ≤ S) (ht : S ≤ t)
    (hi : IntegrableOn (fun s => ‖fderiv ℝ v (θ,s) (0,1)‖ ^ 2) (Ioi S)) :
    ‖v (θ,t)‖ ^ 2 ≤ 2 * ‖v (θ,S)‖ ^ 2 +
      2 * (t - S) * ∫ s in Ioi S, ‖fderiv ℝ v (θ,s) (0,1)‖ ^ 2 := by
  let f := fun s => fderiv ℝ v (θ,s) (0,1)
  have hc : ContinuousOn f (Icc S t) := by
    intro s hs
    exact ((TailAux.nearAt (TailAux.nearDirection hv (0,1)) (z := (θ,s)) (hS.trans hs.1)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => depth_derivative ((TailAux.nearAt hv (z := (θ,s)) (hS.trans ((uIcc_of_le ht ▸ hs).1))).differentiableAt (by simp)))
    (hc.intervalIntegrable_of_Icc ht)
  have hftc : ‖v (θ,t)‖ ≤ ‖v (θ,S)‖ + ∫ s in Ioc S t, ‖f s‖ := by
    calc
      _ ≤ ‖v (θ,t) - v (θ,S)‖ + ‖v (θ,S)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [← he, ← intervalIntegral.integral_of_le ht]
                  exact (add_le_add_left (intervalIntegral.norm_integral_le_integral_norm (f := f) ht) _).trans_eq (add_comm _ _)
  have hsq : MemLp (fun s => ‖f s‖) 2 (volume.restrict (Ioc S t)) := by
    apply (memLp_two_iff_integrable_sq
      ((hc.norm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).2
    exact hi.mono_set fun _ hs => hs.1
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun s => ‖f s‖) (ENNReal.ofReal 2) (volume.restrict (Ioc S t)) by
      simpa using hsq)
    (show MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Ioc S t)) from
      memLp_const _)
  norm_num only [Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one, Real.rpow_two,
    integral_const, Measure.restrict_apply_univ, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht), smul_eq_mul] at hcs
  simp only [← Real.sqrt_eq_rpow] at hcs
  have hmono := integral_mono_measure
    (Measure.restrict_mono (show Ioc S t ⊆ Ioi S from fun _ hs => hs.1) le_rfl)
    (ae_of_all _ fun s => sq_nonneg ‖f s‖) hi
  have hbd := hftc.trans (add_le_add_right (hcs.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _))) _)
  let e := ∫ s in Ioi S, ‖f s‖ ^ 2
  let a := ‖v (θ,S)‖
  let b := √e * √(t-S)
  have he0 : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hb : b ^ 2 = e * (t-S) := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt he0, Real.sq_sqrt (sub_nonneg.mpr ht)]
  change ‖v (θ,t)‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (t-S) * e
  exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans (by
    change (a + b) ^ 2 ≤ _
    nlinarith [sq_nonneg (a-b)])
private theorem slice_sublinear {v : LiftFunction d m} {n : Point d} (hn : ‖n‖ = 1) (hv : LiftClass n v) :
    Tendsto (fun t : ℝ => (∫ θ, ‖v (θ,t)‖ ^ 2 ∂torus d) / t) atTop (𝓝 0) := by
  let f := fun z : CArg d => fderiv ℝ v z (0,1)
  have hm : MemLp f 2 (cylinderMeasure d) := by
    simp only [f, vertical_fderiv n hn]
    apply MemLp.neg
    apply memLp_finsetSum
    intro i _
    exact (deriv_mem hv i).const_smul (n i)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  let M := fun t => ∫ θ, ‖v (θ,t)‖ ^ 2 ∂torus d
  let E := fun S => ∫ t in Ioi S, ∫ θ, ‖f (θ,t)‖ ^ 2 ∂torus d
  have hEt : Tendsto E atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hE S : 0 ≤ E S := integral_nonneg fun t => integral_nonneg fun θ => sq_nonneg _
  have hM S : 0 ≤ M S := integral_nonneg fun _ => sq_nonneg _
  have hbound S t (hS : 0 ≤ S) (ht : S ≤ t) : M t ≤ 2 * M S + 2 * (t-S) * E S := by
    have hi' : Integrable (fun z => ‖f z‖ ^ 2) ((torus d).prod (volume.restrict (Ioi S))) :=
      hi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi hS) le_rfl))
    have hF := hi'.integral_prod_left
    have h := integral_mono_ae (slice_sq_integrable hv.1 (hS.trans ht))
      (((slice_sq_integrable hv.1 hS).const_mul 2).add (hF.const_mul (2 * (t-S)))) (by
        filter_upwards [hi'.prod_right_ae] with θ hθ
        exact point_depth_bound hv.1 θ hS ht hθ)
    simp only [Pi.add_apply, integral_add ((slice_sq_integrable hv.1 hS).const_mul 2)
      (hF.const_mul _), integral_const_mul] at h
    have he : (∫ θ, (∫ r in Ioi S, ‖f (θ,r)‖ ^ 2) ∂torus d) = E S :=
      integral_integral_swap hi'
    rwa [he] at h
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨S, hS, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hEt.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)))).exists
  have hlim : Tendsto (fun t : ℝ => 2 * M S / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine eventually_atTop.mp ((eventually_ge_atTop (max S 1)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))) |>.mono ?_)
  rintro t ⟨hst, hl⟩
  have ht : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans hst)
  have hb := div_le_div_of_nonneg_right (hbound S t hS ((le_max_left _ _).trans hst)) ht.le
  have hEt' : 2 * (t-S) * E S / t ≤ 2 * E S := by
    rw [div_le_iff₀ ht]
    nlinarith [mul_nonneg hS (hE S)]
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (hM t) ht.le)]
  rw [add_div] at hb
  exact hb.trans_lt (by linarith)


private theorem integral_compact_depth {f : CArg d → ℝ} (hc : ContinuousOn f (cylinder d)) {R : ℝ}
    (hR : ∀ θ t, R < t → f (θ,t) = 0) : Integrable f (cylinderMeasure d) := by
  rw [cylinder_measure_restrict]
  obtain ⟨Kθ, hKθ, hcell⟩ := dataCellCompact d
  let K := Kθ ×ˢ Icc (0 : ℝ) R
  have hK : IsCompact K := hKθ.prod isCompact_Icc
  have hc' : ContinuousOn f K := hc.mono fun _ hz => hz.2.1
  refine ((hc'.integrableOn_compact hK).mono_measure Measure.restrict_le_self)
    |>.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem ((cell_measurable d).prod measurableSet_Ioi)] with z hz hnot
  exact hR _ _ (lt_of_not_ge fun ht => hnot ⟨hcell hz.1, hz.2.le, ht⟩)
private theorem smooth_depth_smul {u : LiftFunction d m} {b : ℝ → ℝ}
    (hu : SmoothNear (cylinder d) u) (hb : ContDiff ℝ ∞ b) :
    SmoothNear (cylinder d) (fun z => b z.2 • u z) := by
  obtain ⟨U,hU,hsub,hu⟩ := hu
  exact ⟨U,hU,hsub, (hb.comp contDiff_snd).contDiffOn.smul hu⟩

private def liftCut (R t : ℝ) : ℝ := Real.smoothTransition (2 - t / R)
private theorem liftCut_smooth (R : ℝ) : ContDiff ℝ ∞ (liftCut R) :=
  Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2 - t / R) by fun_prop)
private theorem liftCut_one {R t : ℝ} (hR : 0 < R) (ht : t ≤ R) : liftCut R t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(div_le_iff₀ hR).2 (show t ≤ 1 * R by simpa using ht)])
private theorem liftCut_zero {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ t) : liftCut R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hR).2 ht))
private theorem liftCut_deriv_bound : ∃ C ≥ 0, ∀ R > 0, ∀ t,
    ‖deriv (liftCut R) t‖ ≤ C / R ∧ (t ∉ Icc R (2 * R) → deriv (liftCut R) t = 0) := by
  have h0 (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition x = 0 := by
    rcases not_and_or.mp hx with hl | hh
    · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
        (show ∀ᶠ y in 𝓝 x, y < 0 from Iio_mem_nhds (lt_of_not_ge hl)).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq, deriv_const]
    · have he : (Real.smoothTransition : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
        (show ∀ᶠ y in 𝓝 x, 1 < y from Ioi_mem_nhds (lt_of_not_ge hh)).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun R hR t => ?_⟩
  have hlin : HasDerivAt (fun s : ℝ => 2 - s / R) (-1 / R) t := by
    simpa [neg_div] using ((hasDerivAt_id t).div_const R).const_sub 2
  have hd : deriv (liftCut R) t = deriv Real.smoothTransition (2 - t / R) * (-1 / R) :=
    ((hs.differentiable (by simp) _).hasDerivAt.comp t hlin).deriv
  have hB (x) : ‖deriv Real.smoothTransition x‖ ≤ max 0 C := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_max_right _ _)
    · simp [h0 x hx]
  refine ⟨?_, fun ht => ?_⟩
  · rw [hd, norm_mul, norm_div, Real.norm_of_nonneg hR.le, norm_neg, norm_one, one_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hB _) hR.le
  · rw [hd, h0, zero_mul]
    intro h
    apply ht
    have h₁ : 1 ≤ t / R := by linarith [h.2]
    have h₂ : t / R ≤ 2 := by linarith [h.1]
    exact ⟨by simpa using (le_div_iff₀ hR).1 h₁, (div_le_iff₀ hR).1 h₂⟩
private theorem cutoff_product_rule {v : LiftFunction d m} (hv : SmoothNear (cylinder d) v)
    (R : ℝ) (n : Point d) (i : Fin d) {z : CArg d} (hz : 0 ≤ z.2) :
    liftDeriv n i (fun z => liftCut R z.2 • v z) z =
      liftCut R z.2 • liftDeriv n i v z - (deriv (liftCut R) z.2 * n i) • v z := by
  have hb := (liftCut_smooth R).differentiable (by simp) z.2
  have hbc : DifferentiableAt ℝ (fun z : CArg d => liftCut R z.2) z :=
    hb.comp z differentiableAt_snd
  have hd : fderiv ℝ (fun z : CArg d => liftCut R z.2) z =
      (fderiv ℝ (liftCut R) z.2).comp (ContinuousLinearMap.snd ℝ (Point d) ℝ) := by
    exact (fderiv_comp z hb differentiableAt_snd).trans (by rw [fderiv_snd])
  unfold liftDeriv
  rw [fderiv_fun_smul hbc
    ((TailAux.nearAt hv hz).differentiableAt (by simp)), add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    hd]
  simp [sub_eq_add_neg, neg_smul, mul_comm]
private theorem cutoff_vertical_integrable {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z => deriv (liftCut R) z.2 ^ 2 * ‖v z‖ ^ 2) (cylinderMeasure d) := by
  obtain ⟨_, _, h⟩ := liftCut_deriv_bound
  apply integral_compact_depth (R := 2 * R)
  · intro z hz
    exact ((((liftCut_smooth R).continuous_deriv (by simp)).continuousAt.comp
      continuousAt_snd).pow 2 |>.mul ((TailAux.nearAt hv hz).continuousAt.norm.pow 2)).continuousWithinAt
  · intro θ t ht
    simp [(h R hR t).2 (fun hs => (not_le_of_gt ht) hs.2)]
private theorem cutoff_vertical_error {v : LiftFunction d m} {n : Point d} (hn : ‖n‖ = 1) (hv : LiftClass n v) :
    Tendsto (fun R : ℝ => ∫ z, deriv (liftCut R) z.2 ^ 2 * ‖v z‖ ^ 2
      ∂cylinderMeasure d) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := liftCut_deriv_bound
  let M := fun t => ∫ θ, ‖v (θ,t)‖ ^ 2 ∂torus d
  let f := fun R (z : CArg d) => deriv (liftCut R) z.2 ^ 2 * ‖v z‖ ^ 2
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hsmall : 0 < ε / (4 * (C ^ 2 + 1)) := by positivity
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((slice_sublinear hn hv).eventually (gt_mem_nhds hsmall))
  refine ⟨max 1 S, fun R hR => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hf : Integrable (f R) (cylinderMeasure d) := cutoff_vertical_integrable hv.1 hR₀
  have hnon : 0 ≤ ∫ z, f R z ∂cylinderMeasure d := integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change dist (∫ z, f R z ∂cylinderMeasure d) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg hnon, cylinderMeasure, integral_prod_symm _ hf]
  have he : (fun t => ∫ θ, f R (θ,t) ∂torus d) =
      fun t => deriv (liftCut R) t ^ 2 * M t := by
    funext t
    exact integral_const_mul (μ := torus d) (deriv (liftCut R) t ^ 2) (fun θ => ‖v (θ,t)‖ ^ 2)
  rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc R (2*R)) (fun t ht => by simp [(hb R hR₀ t).2 ht])]
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr
    (show Icc R (2*R) ⊆ Ioi (0 : ℝ) from fun _ ht => hR₀.trans_le ht.1)]
  have hle : (∫ t in Icc R (2*R), deriv (liftCut R) t ^ 2 * M t) ≤
      (C ^ 2 * (2 * (ε / (4 * (C ^ 2 + 1)))) / R) * R := by
    have hm : IntegrableOn (fun t => deriv (liftCut R) t ^ 2 * M t) (Icc R (2*R)) := by
      have hi := hf.integral_prod_right
      rw [he] at hi
      exact hi.mono_measure (Measure.restrict_mono (fun _ ht => hR₀.trans_le ht.1) le_rfl)
    calc
      _ ≤ ∫ t in Icc R (2*R), C ^ 2 * (2 * (ε / (4 * (C ^ 2 + 1)))) / R := by
        apply integral_mono_ae hm (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have ht₀ : 0 < t := hR₀.trans_le ht.1
        have hMt := (div_lt_iff₀ ht₀).1 (hS t ((le_max_right _ _).trans (hR.trans ht.1)))
        have hMt' : M t ≤ (ε / (4 * (C ^ 2 + 1))) * (2 * R) :=
          hMt.le.trans (mul_le_mul_of_nonneg_left ht.2 hsmall.le)
        have hd := pow_le_pow_left₀ (norm_nonneg _) (hb R hR₀ t).1 2
        rw [Real.norm_eq_abs, sq_abs] at hd
        refine (mul_le_mul hd hMt' (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
        field_simp
      _ = _ := by
        rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*R-R), smul_eq_mul]
        ring
  refine hle.trans_lt ?_
  rw [div_mul_cancel₀ _ hR₀.ne']
  have hratio : C ^ 2 * (2 * (ε / (4 * (C ^ 2 + 1)))) =
      (2 * C ^ 2 * ε) / (4 * (C ^ 2 + 1)) := by ring
  rw [hratio, div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg C) hε.le]

private theorem fderiv_zero_above {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : CArg d → E} {R : ℝ} (hR : ∀ θ t, R ≤ t → v (θ,t) = 0) {z : CArg d} (hz : R < z.2) : fderiv ℝ v z = 0 := by
  have he : v =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with y hy
    exact hR y.1 y.2 hy.le
  simp only [he.fderiv_eq, fderiv_zero, Pi.zero_apply]
private theorem test_grad_mem {n : Point d} {v : LiftFunction d 1}
    (h : LiftTest .conormal v) : MemLp (Kink.grad n v) 2 (cylinderMeasure d) := by
  obtain ⟨R, hR⟩ := h.2.2.1
  apply MemLp.of_eval_piLp
  intro i
  have hs := TailAux.nearDirection h.1 (project n (basis i), -n i)
  have hm : MemLp (liftDeriv n i v) 2 (cylinderMeasure d) := by
    apply (memLp_two_iff_integrable_sq_norm (cylinder_measurable hs)).2
    apply integral_compact_depth (R := R)
    · intro z hz
      exact (((TailAux.nearAt hs hz).continuousAt.norm).pow 2).continuousWithinAt
    · intro θ t ht
      simp [fderiv_zero_above hR (z := (θ,t)) ht]
  exact hm.eval_piLp 0

private theorem grad_mem {n : Point d} {v : LiftFunction d 1}
    (hv : LiftClass n v) : MemLp (Kink.grad n v) 2 (cylinderMeasure d) :=
  MemLp.of_eval_piLp fun i => (deriv_mem hv i).eval_piLp 0

private theorem cutoff_grad_error {v : LiftFunction d 1} (hv : SmoothNear (cylinder d) v)
    {n : Point d} (hn : ‖n‖ = 1) (R : ℝ) {z : CArg d} (hz : 0 ≤ z.2) :
    ‖Kink.grad n (fun y => liftCut R y.2 • v y) z - Kink.grad n v z‖ ^ 2 ≤
      2 * ((liftCut R z.2 - 1) ^ 2 * ‖Kink.grad n v z‖ ^ 2 +
        deriv (liftCut R) z.2 ^ 2 * ‖v z‖ ^ 2) := by
  let a := liftCut R z.2 - 1
  let b := deriv (liftCut R) z.2
  let N : Point d := v z 0 • n
  have hN : ‖N‖ ^ 2 = ‖v z‖ ^ 2 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have he : Kink.grad n (fun y => liftCut R y.2 • v y) z - Kink.grad n v z =
      a • Kink.grad n v z - b • N := by
    apply PiLp.ext
    intro i
    simp only [Kink.grad, vec, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, cutoff_product_rule hv R n i hz, a, b, N]
    ring
  rw [he]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a • Kink.grad n v z) (b • N)) 2
  rw [norm_smul, norm_smul] at hh
  have hbnd : (‖a‖ * ‖Kink.grad n v z‖ + ‖b‖ * ‖N‖) ^ 2 ≤
      2 * ((‖a‖ * ‖Kink.grad n v z‖) ^ 2 + (‖b‖ * ‖N‖) ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ * ‖Kink.grad n v z‖ - ‖b‖ * ‖N‖)]
  simpa only [mul_pow, Real.norm_eq_abs, sq_abs, hN] using hh.trans hbnd

/-- NOTE §7. The finite projected energy admits smooth compact-depth
approximation preserving every value of the bottom trace. -/
public theorem KinkTraceApprox.proof : KinkTraceApprox.Stmt := by
  intro d n hn v hv ε hε
  let F := Kink.grad n v
  have hf : MemLp F 2 (cylinderMeasure d) := grad_mem hv
  let u := fun R (z : CArg d) => liftCut (max 1 R) z.2 • v z
  have htest R : LiftTest .conormal (u R) := by
    have hp : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    exact ⟨smooth_depth_smul hv.1 (liftCut_smooth _),
      fun t ht θ k => congrArg (liftCut (max 1 R) t • ·) (hv.2.1 t ht θ k),
      ⟨2 * max 1 R, fun θ t ht => by simp [u, liftCut_zero hp ht]⟩,
      fun hb => by cases hb⟩
  let J := fun R => Kink.grad n (u R)
  have hj (R) : MemLp (J R) 2 (cylinderMeasure d) := test_grad_mem (htest R)
  let A := fun R (z : CArg d) => (liftCut (max 1 R) z.2 - 1) ^ 2 * ‖F z‖ ^ 2
  let B := fun R (z : CArg d) => deriv (liftCut (max 1 R)) z.2 ^ 2 * ‖v z‖ ^ 2
  have hAN R z : ‖A R z‖ ≤ ‖F z‖ ^ 2 := by
    rw [Real.norm_of_nonneg (by dsimp [A]; positivity)]
    have hk := Real.smoothTransition.nonneg (2 - z.2 / max 1 R)
    have hk' := Real.smoothTransition.le_one (2 - z.2 / max 1 R)
    change (Real.smoothTransition _ - 1) ^ 2 * _ ≤ _
    exact (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖F z‖)).trans_eq (one_mul _)
  have hAM R : AEStronglyMeasurable (A R) (cylinderMeasure d) := by
    have hc : Continuous (fun z : CArg d => (liftCut (max 1 R) z.2 - 1) ^ 2) := by
      exact (((liftCut_smooth _).continuous.comp continuous_snd).sub continuous_const).pow 2
    exact hc.aestronglyMeasurable.mul (hf.aestronglyMeasurable.norm.pow 2)
  have hAI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hAt : Tendsto (fun R => ∫ z, A R z ∂cylinderMeasure d) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (f := fun _ : CArg d => (0 : ℝ)) (fun z => ‖F z‖ ^ 2) (Eventually.of_forall hAM)
      (Eventually.of_forall fun R => ae_of_all _ (hAN R)) hAI (ae_of_all _ fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop z.2] with R hR
        simp [A, liftCut_one (zero_lt_one.trans_le (le_max_left _ _))
          (hR.trans (le_max_right _ _))])
  have hBt : Tendsto (fun R => ∫ z, B R z ∂cylinderMeasure d) atTop (𝓝 0) := by
    apply (cutoff_vertical_error hn hv).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    simp [B, max_eq_right hR]
  have hbound (R : ℝ) : normLp 2 (cylinderMeasure d) (fun z => J R z - F z) ^ 2 ≤
      2 * ((∫ z, A R z ∂cylinderMeasure d) + ∫ z, B R z ∂cylinderMeasure d) := by
    have ha := hAI.mono' (hAM R) (ae_of_all _ (hAN R))
    have hb : Integrable (B R) (cylinderMeasure d) :=
      cutoff_vertical_integrable hv.1 (zero_lt_one.trans_le (le_max_left _ _))
    change normLp 2 (cylinderMeasure d) (J R - F) ^ 2 ≤ _
    rw [TailAux.normLpTwoSq ((hj R).sub hf), ← integral_add ha hb, ← integral_const_mul]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm ((hj R).sub hf).aestronglyMeasurable).1 ((hj R).sub hf))
      ((ha.add hb).const_mul 2)
    filter_upwards [depth_ae (d := d)] with z hz
    exact cutoff_grad_error hv.1 hn (max 1 R) hz.le
  have ht : Tendsto (fun R => normLp 2 (cylinderMeasure d) (fun z => J R z - F z) ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hbound
      (by simpa only [add_zero, mul_zero] using (hAt.add hBt).const_mul 2)
  obtain ⟨R, hR⟩ := (ht.eventually (gt_mem_nhds (pow_pos hε 2))).exists
  refine ⟨u R, htest R, fun θ => ?_, ?_⟩
  · simp [u, liftCut_one (zero_lt_one.trans_le (le_max_left _ _))
      (zero_le_one.trans (le_max_left _ _))]
  · have hp : exponent 2 = 2 := by norm_num [exponent]
    refine ⟨by rw [hp]; exact (hj R).sub hf, ?_⟩
    exact le_of_lt ((sq_lt_sq₀ (by unfold normLp; exact lpNorm_nonneg) hε.le).mp hR)

end BoundaryLayers
