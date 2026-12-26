/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The coercive expansion estimate. SLN L10746–10758 and L10884–10926,
and PROOF §§5.1–5.2 for the two boundary conditions. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers
namespace ExpansionEstimate

variable {d m : ℕ}

public theorem globalSmoothNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : ContDiff ℝ ∞ f) : SmoothNear S f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

public theorem log_one_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ bdryLog ε := by
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have ht : (3 : ℝ) ≤ 2 + ε⁻¹ := by linarith
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
    _ ≤ Real.log (2 + ε⁻¹) :=
      Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans ht)

public theorem lp_nonneg {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) : 0 ≤ normLp 2 μ f :=
  ENNReal.toReal_nonneg

public theorem lp_dominated {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → E} {g : X → F} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) : LpBound 2 μ f (C * normLp 2 μ g) := by
  have hg' : MemLp (C • fun x => ‖g x‖) 2 μ := hg.norm.const_smul C
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(C • fun x => ‖g x‖) x‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (norm_nonneg _)] using h
  have hn := ENNReal.toReal_mono hg'.eLpNorm_ne_top (eLpNorm_mono_ae hf hb)
  simp only [toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC,
    lpNorm_norm hg.aestronglyMeasurable] at hn
  exact ⟨by simpa only [exponent, ENNReal.ofReal_ofNat] using hg'.mono hf hb, by simpa only [normLp, exponent, ENNReal.ofReal_ofNat] using hn⟩

public theorem smooth_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f g : Point d → E} (hf : SmoothNear S f) (hg : SmoothNear S g) :
    SmoothNear S (f - g) := by
  obtain ⟨V, hV, hSV, hf⟩ := hf
  obtain ⟨W, hW, hSW, hg⟩ := hg
  exact ⟨V ∩ W, hV.inter hW, subset_inter hSV hSW,
    (hf.mono inter_subset_left).sub (hg.mono inter_subset_right)⟩

public theorem grad_smooth {S : Set (Point d)} {u : Field d m} (hu : SmoothNear S u) :
    SmoothNear S (gradVec u) := by
  obtain ⟨V, hV, hSV, hu⟩ := hu
  refine ⟨V, hV, hSV, ?_⟩
  apply PiLp.contDiff_toLp.comp_contDiffOn
  apply contDiffOn_pi.mpr
  rintro ⟨i, α⟩
  have hdu := (hu.fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := basis i))
  exact (contDiff_piLp_apply (i := α) 2).comp_contDiffOn hdu

public theorem bulk_lp {E : Type*} [NormedAddCommGroup E] {Ω : Domain d}
    {f : Point d → E} (hf : ContinuousOn f (closure Ω.interior)) :
    MemLp f 2 (bulk Ω) := by
  have hK := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure (s := Ω.interior), Ω.bounded.closure⟩
  let : IsFiniteMeasure (volume.restrict (closure Ω.interior)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.norm
  refine (MemLp.of_bound (p := 2) (hf.aestronglyMeasurable isClosed_closure.measurableSet)
    M ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx =>
      hM (mem_image_of_mem _ hx))).mono_measure (Measure.restrict_mono subset_closure le_rfl)

public theorem smooth_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) : ContinuousOn f S := by
  obtain ⟨V, _, hSV, hf⟩ := hf
  exact hf.continuousOn.mono hSV

public theorem restrict_lp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {S : Set X} {f : X → E} (hf : MemLp f 2 μ) :
    normLp 2 (μ.restrict S) f ≤ normLp 2 μ f := by
  simp only [normLp, exponent, ENNReal.ofReal_ofNat, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

public theorem oscillating_elliptic {A : Coeff d m} {ell : ℝ}
    (hA : Elliptic ell A) (ε : ℝ) : Elliptic ell (oscillating A ε) :=
  ⟨hA.1, fun x => hA.2 (ε⁻¹ • x)⟩

private theorem coercive_point {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (W : FluxField d m) (x : Point d) :
    ell * ‖W x‖ ^ 2 ≤ gradientPair A W W x := by
  have hn : gradientNormSq (fun i α => W x (i, α)) = ‖W x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hp : energyForm A x (fun i α => W x (i, α)) = gradientPair A W W x := by
    simp only [energyForm, gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, vec, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  rw [← hn, ← hp]
  exact (hA.2 x _).1

private theorem pairing {μ : Measure (Point d)} {G W : FluxField d m}
    (hG : MemLp G 2 μ) (hW : MemLp W 2 μ) :
    Integrable (fun x => inner ℝ (G x) (W x)) μ ∧
    |∫ x, inner ℝ (G x) (W x) ∂μ| ≤ normLp 2 μ G * normLp 2 μ W := by
  have hEq : (fun x => inner ℝ (hG.toLp G x) (hW.toLp W x)) =ᵐ[μ]
      fun x => inner ℝ (G x) (W x) := by
    filter_upwards [hG.coeFn_toLp, hW.coeFn_toLp] with x hx hy
    rw [hx, hy]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr hEq, ?_⟩
  rw [← integral_congr_ae hEq, ← L2.inner_def]
  simpa only [Lp.norm_toLp, toReal_eLpNorm, normLp, exponent, ENNReal.ofReal_ofNat] using
    (abs_real_inner_le_norm (hG.toLp G) (hW.toLp W))

private theorem coercive_integral {A : Coeff d m} {ell : ℝ} {μ : Measure (Point d)}
    {W : FluxField d m} (hA : Elliptic ell A) (hW : MemLp W 2 μ)
    (hI : Integrable (gradientPair A W W) μ) :
    ell * normLp 2 μ W ^ 2 ≤ ∫ x, gradientPair A W W x ∂μ := by
  have hs : Integrable (fun x => ‖W x‖ ^ 2) μ := hW.norm.integrable_sq
  have he : normLp 2 μ W ^ 2 = ∫ x, ‖W x‖ ^ 2 ∂μ := by
    rw [normLp, show exponent 2 = 2 by norm_num [exponent],
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hW.aestronglyMeasurable]
    norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rw [he, ← integral_const_mul]
  exact integral_mono_ae (hs.const_mul ell) hI (ae_of_all _ (coercive_point hA W))

private theorem coord_derivative_bound {f : FluxField d m} (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (fderiv ℝ f) 2 volume) (j : Fin d × Fin m) :
    LpBound 2 volume (fderiv ℝ fun x => f x j) (normLp 2 volume (fderiv ℝ f)) := by
  let P : Vec (Fin d × Fin m) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 _ j
  have hcoord : ContDiff ℝ ∞ (fun x => f x j) := P.contDiff.comp hf
  have hh : ∀ x, ‖fderiv ℝ (fun y => f y j) x‖ ≤ ‖fderiv ℝ f x‖ := by
    intro x
    have he := (P.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show (fun y => f y j) = P ∘ f from rfl, he]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact (PiLp.norm_apply_le _ j).trans ((fderiv ℝ f x).le_opNorm v)
  simpa only [one_mul] using lp_dominated
    (hcoord.continuous_fderiv (by simp)).aestronglyMeasurable hdf zero_le_one
    (ae_of_all _ fun x => by simpa only [one_mul] using hh x)

private theorem flux_pair_sum (B : Fin d → Fin m → FluxField d m) (f W : FluxField d m)
    (x : Point d) :
    inner ℝ (bdryApply B f x) (W x) =
      ∑ k, ∑ β, f x (k, β) * inner ℝ (B k β x) (W x) := by
  simp [bdryApply, sum_inner, real_inner_smul_left]

end ExpansionEstimate

open ExpansionEstimate

/-- Energy estimate from the exact weak residual and the two flux tests.
SLN L10884–10926 and PROOF §§5.1–5.2. -/
public theorem BdryExpansionEnergy.of_inputs (equation : BdryExpansionEquation.Stmt)
    (residual : BdryResidualBounds.Stmt) (dirichlet : BdryDirichletFluxTest.Stmt)
    (neumann : BdryNeumannFluxTest.Stmt) : BdryExpansionEnergy.Stmt := by
  intro d m Ω A ell ell₀ χ H Φ hd hA hH hs hχ hΦ
  obtain ⟨CR, hCR, hR⟩ := residual Ω A ell ell₀ χ H Φ hd hA hH hs hχ hΦ
  obtain ⟨CD, hCD, hD⟩ := dirichlet Ω A ell χ H Φ hd hA hs hχ hΦ
  obtain ⟨CN, hCN, hN⟩ := neumann Ω A ell χ H Φ hd hA hs hχ hΦ
  have hell := hA.1
  let K : ℝ := (d : ℝ) * (m : ℝ) * (CD + CN)
  refine ⟨(CR + K) / ell, by dsimp [K]; positivity, ?_⟩
  intro ε M bc U F u u₀ f hp hf
  have ⟨hε, hε₁, _, _, _, hU⟩ := hp
  have ⟨hfs, _, hfm, hdf, _⟩ := hf
  let w := bdryExpansion u u₀ U f
  let W := gradVec w
  let G := bdryResidual A H ε U u₀ f
  let B := bdryFluxDefect A H U ε
  let L := bdryLog ε
  let T := M + normLp 2 (bulk Ω) F
  let N := normLp 2 (bulk Ω) W
  have hL : 1 ≤ L := log_one_le hε hε₁
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLL : L ≤ L ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0]
  have hM : 0 ≤ M := (lp_nonneg _ _).trans hfm.2
  have hT : 0 ≤ T := add_nonneg hM (lp_nonneg _ _)
  have hMT : M ≤ T := le_add_of_nonneg_right (lp_nonneg _ _)
  have hN0 : 0 ≤ N := lp_nonneg _ _
  obtain ⟨hw, _, _, _, hb, hweak⟩ := equation Ω A H χ U ε bc F u u₀ f hd hs hp hfs
  have hzero (hbc : bc = .dirichlet) : EqOn w 0 (boundary Ω) := by
    subst bc
    exact hb
  have hW : MemLp W 2 (bulk Ω) := bulk_lp (smooth_continuous (grad_smooth hw))
  obtain ⟨hI, _, hidentity⟩ := hweak w hw hzero
  have hG : LpBound 2 (bulk Ω) G (ε * (CR * L * T)) := (hR ε M bc U F u u₀ f hp hf).1
  obtain ⟨hGint, hGpair⟩ := pairing
    (show MemLp G 2 (bulk Ω) by simpa only [exponent, ENNReal.ofReal_ofNat] using hG.1) hW
  let p := fun k β x => f x (k, β) * inner ℝ (B k β x) (W x)
  have hcol (k : Fin d) (β : Fin m) : Integrable (p k β) (bulk Ω) ∧
      |∫ x, p k β x ∂bulk Ω| ≤ (CD + CN) * ε * L ^ 2 * M * N := by
    have ha : ContDiff ℝ ∞ (fun x => f x (k, β)) :=
      (contDiff_piLp_apply (i := (k, β)) 2).comp hfs
    have hdFm : MemLp (fderiv ℝ f) 2 volume := by
      simpa only [exponent, ENNReal.ofReal_ofNat] using hdf.1
    obtain ⟨hda, hdan⟩ := coord_derivative_bound hfs hdFm (k, β)
    have hdav : MemLp (fderiv ℝ fun x => f x (k, β)) 2 volume := by
      simpa only [exponent, ENNReal.ofReal_ofNat] using hda
    have hdaM := hdan.trans hdf.2
    cases bc
    · obtain ⟨hi, hn⟩ := hD ε U hε hε₁ hU k β (fun x => f x (k, β)) w
        (globalSmoothNear ha) hw (hzero rfl)
      refine ⟨hi, hn.trans ?_⟩
      have hr := (restrict_lp (S := Ω.interior) hdav).trans hdaM
      have hC : CD * ε ≤ (CD + CN) * ε * L ^ 2 := by
        calc
          CD * ε ≤ (CD + CN) * ε := by gcongr; linarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (hL.trans hLL)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hC hr (lp_nonneg _ _) (by positivity)) hN0
    · obtain ⟨hi, hn⟩ := hN ε U hε hε₁ hU k β (fun x => f x (k, β)) w ha hdav hw
      refine ⟨hi, hn.trans ?_⟩
      apply mul_le_mul_of_nonneg_right _ hN0
      apply mul_le_mul _ hdaM (lp_nonneg _ _) (by positivity)
      gcongr
      linarith
  have hsInt : Integrable (fun x => ∑ k, ∑ β, p k β x) (bulk Ω) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun β _ => (hcol k β).1
  have hsum : |∫ x, (∑ k, ∑ β, p k β x) ∂bulk Ω| ≤ K * ε * L ^ 2 * M * N := by
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun β _ => (hcol k β).1)]
    simp_rw [integral_finsetSum _ (fun β _ => (hcol _ β).1)]
    calc
      _ ≤ ∑ k : Fin d, |∑ β : Fin m, ∫ x, p k β x ∂bulk Ω| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _k : Fin d, ∑ _β : Fin m, (CD + CN) * ε * L ^ 2 * M * N := by
        refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs ..).trans ?_
        exact Finset.sum_le_sum fun β _ => (hcol k β).2
      _ = _ := by simp [K]; ring
  have hweak' : (∫ x, gradientPair (oscillating A ε) W W x ∂bulk Ω) =
      (∫ x, inner ℝ (G x) (W x) ∂bulk Ω) - ∫ x, (∑ k, ∑ β, p k β x) ∂bulk Ω := by
    rw [hidentity]
    simp only [Pi.sub_apply, inner_sub_left, flux_pair_sum]
    exact integral_sub hGint hsInt
  have hCoer := coercive_integral (oscillating_elliptic hA ε) hW hI
  have hUpper : ell * N ^ 2 ≤ (CR + K) * ε * L ^ 2 * T * N := by
    calc
      ell * N ^ 2 ≤ ∫ x, gradientPair (oscillating A ε) W W x ∂bulk Ω := hCoer
      _ ≤ |∫ x, inner ℝ (G x) (W x) ∂bulk Ω| +
          |∫ x, (∑ k, ∑ β, p k β x) ∂bulk Ω| := by
        rw [hweak']
        exact (le_abs_self _).trans (abs_sub _ _)
      _ ≤ (ε * (CR * L * T)) * N + K * ε * L ^ 2 * M * N := by
        exact add_le_add (hGpair.trans (mul_le_mul_of_nonneg_right hG.2 hN0)) hsum
      _ ≤ (ε * (CR * L ^ 2 * T)) * N + K * ε * L ^ 2 * T * N := by
        gcongr
      _ = _ := by ring
  refine ⟨by simpa only [exponent, ENNReal.ofReal_ofNat] using hW, ?_⟩
  change N ≤ (CR + K) / ell * ε * L ^ 2 * T
  rcases hN0.eq_or_lt with hz | hpos
  · rw [← hz]
    positivity
  · have hc : ell * N ≤ (CR + K) * ε * L ^ 2 * T := by
      apply le_of_mul_le_mul_right _ hpos
      simpa only [pow_two, mul_assoc] using hUpper
    calc
      N = (ell * N) / ell := by field_simp
      _ ≤ ((CR + K) * ε * L ^ 2 * T) / ell := div_le_div_of_nonneg_right hc hell.le
      _ = _ := by ring

end BoundaryLayers
