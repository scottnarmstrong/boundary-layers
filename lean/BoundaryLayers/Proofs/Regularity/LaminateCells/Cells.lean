/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase
import BoundaryLayers.Proofs.Regularity.DenseKinks.Setup
import all BoundaryLayers.Proofs.Kink.LaminateCellColumns.Cells
import all BoundaryLayers.Proofs.Kink.CoefficientAndInputRegularity.CoefficientInput
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Cell profiles of the scalar laminate. -/

noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ContDiff

namespace BoundaryLayers.LaminateCells

@[expose] public def scalar (η s : ℝ) := 1 + η * Kink.cosine s

private theorem profile_bounds (η s : ℝ) :
    1 - |η| ≤ scalar η s ∧ scalar η s ≤ 1 + |η| := by
  have h : |η * Kink.cosine s| ≤ |η| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold scalar
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

public theorem profile_pos {η : ℝ} (hη : |η| < 1) (s : ℝ) : 0 < scalar η s :=
  (sub_pos.mpr hη).trans_le (profile_bounds η s).1

private theorem scalar_smooth (η : ℝ) : ContDiff ℝ ∞ (scalar η) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private theorem scalar_periodic (η : ℝ) : Function.Periodic (scalar η) 1 := by
  intro s
  unfold scalar Kink.cosine
  rw [mul_add, mul_one, Real.cos_add_two_pi]

public theorem effective_pos {η : ℝ} (hη : |η| < 1) : 0 < √(1 - η ^ 2) := by
  apply Real.sqrt_pos.2
  nlinarith [sq_abs η, mul_pos (sub_pos.mpr hη) (show 0 < 1 + |η| by positivity)]

private theorem harmonic_integral {η : ℝ} (hη : |η| < 1) :
    (∫ s in (0 : ℝ)..1, 1 / scalar η s) = (√(1 - η ^ 2))⁻¹ := by
  let a := √(1 - η ^ 2)
  have ha : 0 < a := effective_pos hη
  have ha2 : a ^ 2 = 1 - η ^ 2 := Real.sq_sqrt (Real.sqrt_pos.mp ha).le
  have ha1 : 0 < 1 + a := by positivity
  let q := -η / (1 + a)
  have hq : |q| < 1 := by
    rw [show q = -η / (1 + a) from rfl, abs_div, abs_neg, abs_of_pos ha1, div_lt_one ha1]
    linarith
  have hnum : 1 - q ^ 2 = a * (1 + q ^ 2) := by
    dsimp [q]
    field_simp [ha1.ne']
    linear_combination -(1 + a) * ha2
  have hcos : -2 * q = η * (1 + q ^ 2) := by
    dsimp [q]
    field_simp [ha1.ne']
    linear_combination -η * ha2
  have hw : (q : ℂ) ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hq
  have hP := HarmonicOnNhd.circleAverage_poissonKernel_smul
    (harmonicOnNhd_const (E := ℂ) (s := Metric.closedBall (0 : ℂ) 1) (1 : ℝ)) hw
  have hkernel (θ : ℝ) :
      poissonKernel 0 (q : ℂ) (circleMap 0 1 θ) =
        a * (1 / (1 + η * Real.cos θ)) := by
    rw [poissonKernel_def]
    simp only [sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_circleMap_zero, abs_one, one_pow]
    rw [Complex.sq_norm, Complex.normSq_sub]
    have hm : (circleMap 0 1 θ * (starRingEnd ℂ) (q : ℂ)).re = Real.cos θ * q := by
      simp [circleMap, Complex.mul_re, Complex.exp_re]
    rw [hm]
    have hden : Complex.normSq (circleMap 0 1 θ) + Complex.normSq (q : ℂ) -
        2 * (Real.cos θ * q) = (1 + q ^ 2) * (1 + η * Real.cos θ) := by
      rw [← Complex.sq_norm, ← Complex.sq_norm, norm_circleMap_zero, abs_one, one_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linear_combination Real.cos θ * hcos
    rw [hden, hnum, mul_comm (1 + q ^ 2), mul_div_mul_right _ _ (by positivity : 1 + q ^ 2 ≠ 0)]
    ring
  have hτ : 2 * Real.pi ≠ 0 := by positivity
  have hp : a * (∫ s in (0 : ℝ)..1, 1 / scalar η s) = 1 := by
    change a * (∫ s in (0 : ℝ)..1,
      (fun θ => 1 / (1 + η * Real.cos θ)) ((2 * Real.pi) * s)) = 1
    rw [intervalIntegral.integral_comp_mul_left (fun θ => 1 / (1 + η * Real.cos θ)) hτ,
      mul_zero, mul_one, smul_eq_mul]
    rw [Real.circleAverage_def] at hP
    change (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      poissonKernel 0 (q : ℂ) (circleMap 0 1 θ) * 1) = 1 at hP
    simp only [mul_one, hkernel, intervalIntegral.integral_const_mul] at hP
    linarith only [show a * ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi),
      1 / (1 + η * Real.cos x))) = 1 by
        rw [mul_left_comm]
        exact hP]
  change _ = a⁻¹
  rw [← one_div]
  apply (eq_div_iff_mul_eq ha.ne').2 (by simpa only [mul_comm] using hp)

private theorem exists_profile {η : ℝ} (hη : |η| < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      (∫ s in (0 : ℝ)..1, f s) = 0 ∧
      ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s := by
  let a := √(1 - η ^ 2)
  let q := fun s => a / scalar η s - 1
  have hs : ContDiff ℝ ∞ q :=
    (contDiff_const.div (scalar_smooth η) (fun s => (profile_pos hη s).ne')).sub contDiff_const
  have hp : Function.Periodic q 1 := fun s => by
    simp only [q, scalar_periodic η s]
  have hm : (∫ s in (0 : ℝ)..1, q s) = 0 := by
    have hc : Continuous (fun s => a / scalar η s) :=
      continuous_const.div (scalar_smooth η).continuous (fun s => (profile_pos hη s).ne')
    unfold q
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    simp_rw [div_eq_mul_inv, ← one_div (scalar η _)]
    rw [intervalIntegral.integral_const_mul, harmonic_integral hη]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (effective_pos hη).ne')
  let F := fun r => ∫ s in (0 : ℝ)..r, q s
  have hd (r : ℝ) : HasDerivAt F (q r) r :=
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
      hs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun r => (hd r).differentiableAt, ?_⟩
    rwa [show deriv F = q from funext fun r => (hd r).deriv]
  have hFp : Function.Periodic F 1 := by
    intro r
    change (∫ s in (0 : ℝ)..r + 1, q s) = _
    rw [hp.intervalIntegral_add_eq_add 0 r (fun b c => hs.continuous.intervalIntegrable b c),
      zero_add, hm, add_zero]
  let f := fun r => F r - ∫ s in (0 : ℝ)..1, F s
  refine ⟨f, hF.sub contDiff_const, fun r => congrArg (· - _) (hFp r), ?_, ?_⟩
  · dsimp only [f]
    rw [intervalIntegral.integral_sub (hF.continuous.intervalIntegrable _ _) intervalIntegrable_const]
    simp
  · intro r
    exact (hd r).sub_const _

private theorem cosine_torusSmooth {d : ℕ} (i : Fin d) :
    TorusSmooth (fun y : Point d => Kink.cosine (y i)) := by
  refine ⟨Real.contDiff_cos.comp (contDiff_const.mul (contDiff_piLp_apply (i := i) 2)), ?_⟩
  have hp : Function.Periodic Kink.cosine 1 := by
    intro s
    unfold Kink.cosine
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  intro y z
  simpa [lattice, vec] using hp.int_mul (z i) (y i)

private theorem elliptic {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1) :
    Elliptic (1 - |η|) (laminate d hd η) := by
  refine ⟨sub_pos.mpr hη, fun y ξ => ?_⟩
  rw [laminate, denseCoefficient, isotropic_energy]
  have hn : 0 ≤ gradientNormSq ξ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := profile_bounds η (y ⟨0, by omega⟩)
  have hupper : 1 + |η| ≤ (1 - |η|)⁻¹ := by
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hη)]
    nlinarith [sq_nonneg |η|]
  exact ⟨mul_le_mul_of_nonneg_right hb.1 hn, mul_le_mul_of_nonneg_right (hb.2.trans hupper) hn⟩

public theorem setup (d : ℕ) (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1) :
    Elliptic (1 - |η|) (laminate d hd η) ∧ SmoothCoefficients (laminate d hd η) ∧
      adjoint (laminate d hd η) = laminate d hd η ∧
      SmoothDatum (kinkDirichlet d hd) ∧ SmoothDatum (kinkNeumann d hd) := by
  have hinputs := KinkInputSmooth.proof (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (kinkDirichlet d hd) (kinkNeumann d hd) (fun _ => rfl) (fun _ _ => rfl)
  exact ⟨elliptic hd hη, DenseKinks.coefficient_smooth (cosine_torusSmooth _) η,
    DenseKinks.coefficient_adjoint _ η, hinputs⟩

variable {d : ℕ}

@[expose] public def columns (i : Fin d) (f : ℝ → ℝ) : Corrector d 1 :=
  fun k _ => if k = i then Kink.profile i f else 0

public theorem column_flux {η : ℝ} (i k l : Fin d) (β : Fin 1) (f : ℝ → ℝ) (h : ℝ)
    (hs : ContDiff ℝ ∞ f) (hf : ∀ r, HasDerivAt f (h / scalar η r - 1) r)
    (ha : ∀ r, 0 < scalar η r) :
    flux (Kink.isotropic (fun y : Point d => scalar η (y i)))
      (fun y => affine k β y + LaminateCells.columns i f k β y) l =
    if l = k then
      if k = i then (fun _ => h • basis 0) else Kink.profile i (scalar η)
    else 0 := by
  classical
  have hb : β = 0 := Subsingleton.elim _ _
  subst β
  have hsm : ContDiff ℝ ∞ (LaminateCells.columns i f k 0) := by
    by_cases hk : k = i
    · simpa [LaminateCells.columns, hk] using profile_smooth i f hs
    · rw [LaminateCells.columns, ite_eq_right hk]
      exact contDiff_const
  have haf : Differentiable ℝ (affine k (0 : Fin 1)) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) k).smulRight (basis (0 : Fin 1))).differentiable
  funext y
  apply PiLp.ext
  intro α
  have hα : α = 0 := Subsingleton.elim _ _
  subst α
  change (∑ j, ∑ γ, Kink.isotropic (fun y : Point d => scalar η (y i)) y l j 0 γ *
    (derivCoord j (fun y : Point d => affine k (0 : Fin 1) y + LaminateCells.columns i f k 0 y) y : Value 1) γ) = _
  have hadd (j : Fin d) :
      derivCoord j (fun y => affine k 0 y + LaminateCells.columns i f k 0 y) y =
        derivCoord j (affine k 0) y + derivCoord j (LaminateCells.columns i f k 0) y := by
    simp [derivCoord, fderiv_fun_add (haf y) (hsm.differentiable (by simp) y)]
  simp only [Fin.sum_univ_one, Kink.isotropic, Matrix.ite_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.zero_apply, ite_eq_left, smul_eq_mul, mul_one, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ l), hadd, affine_deriv]
  by_cases hk : k = i
  · subst k
    simp only [LaminateCells.columns, ite_true, profile_deriv i l f (hs.differentiable (by simp))]
    by_cases hl : l = i
    · subst l
      have hn : scalar η (y i) ≠ 0 := (ha (y i)).ne'
      simp [basis, (hf (y i)).deriv, PiLp.add_apply]
      field_simp
    · simp [basis, hl, Ne.symm hl]
  · simp only [LaminateCells.columns, ite_eq_right hk, derivCoord]
    by_cases hl : l = k
    · subst l
      simp [basis, Kink.profile, vec]
    · simp [hl, Ne.symm hl, basis]

private theorem columns_corrector {η : ℝ} (i : Fin d) (f : ℝ → ℝ) (h : ℝ)
    (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hm : (∫ s in (0 : ℝ)..1, f s) = 0)
    (hf : ∀ r, HasDerivAt f (h / scalar η r - 1) r) (hη : |η| < 1) :
    IsCorrector (Kink.isotropic (fun y : Point d => scalar η (y i))) (LaminateCells.columns i f) := by
  classical
  intro k β
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hk : k = i
    · simpa [LaminateCells.columns, hk] using profile_smooth i f hs
    · rw [LaminateCells.columns, ite_eq_right hk]
      exact contDiff_const
  · intro y z
    by_cases hk : k = i
    · simp only [LaminateCells.columns, ite_eq_left hk]
      have he : f ((y + lattice z) i) = f (y i) := by
        simpa [lattice, vec] using hp.int_mul (z i) (y i)
      simp only [Kink.profile, he]
    · simp [LaminateCells.columns, hk]
  · by_cases hk : k = i
    · rw [LaminateCells.columns, ite_eq_left hk, profile_smul]
      exact (KinkCoordinateAverage.proof i f hs.continuous).1.smul_const _
    · simp [LaminateCells.columns, hk]
  · by_cases hk : k = i
    · rw [LaminateCells.columns, ite_eq_left hk, profile_smul, average, integral_smul_const]
      change average (fun y : Point d => f (y i)) • basis (0 : Fin 1) = 0
      rw [(KinkCoordinateAverage.proof i f hs.continuous).2, hm, zero_smul]
    · simp [LaminateCells.columns, hk, average]
  · intro y
    unfold ellipticOp
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro l _
    rw [column_flux i k l β f h hs hf (profile_pos hη)]
    by_cases hl : l = k
    · subst l
      by_cases hk : k = i
      · simp [hk, derivCoord]
      · rw [ite_eq_left rfl, ite_eq_right hk, profile_deriv i k (scalar η)
          ((scalar_smooth η).differentiable (by simp))]
        simp [basis, hk]
    · simp [hl, derivCoord]


private theorem scalar_average (i : Fin d) (η : ℝ) :
    average (fun y : Point d => scalar η (y i)) = 1 := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hc : Continuous Kink.cosine := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hi := (KinkCoordinateAverage.proof i Kink.cosine hc).1
  unfold average scalar
  rw [integral_add (integrable_const 1) (hi.const_mul η), integral_const_mul]
  change (∫ _ : Point d, (1 : ℝ) ∂torus d) +
    η * average (fun y : Point d => Kink.cosine (y i)) = 1
  rw [(KinkTrigAverage.proof i).2.1]
  simp

public theorem cells (hd : 2 ≤ d) {η : ℝ} (hη : |η| < 1) :
    ∃ (f : ℝ → ℝ) (H : Tensor d 1),
      ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      (∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s) ∧
      HasCells (laminate d hd η) (columns ⟨0, by omega⟩ f) (columns ⟨0, by omega⟩ f) H ∧
      Kink.CellProfile ⟨0, by omega⟩ f (√(1 - η ^ 2)) (columns ⟨0, by omega⟩ f) H := by
  classical
  let i : Fin d := ⟨0, by omega⟩
  let A := laminate d hd η
  let a := √(1 - η ^ 2)
  obtain ⟨he, hsA, ha, _, _⟩ := setup d hd hη
  obtain ⟨f, hs, hp, hm, hf⟩ := exists_profile hη
  obtain ⟨χ, χstar, H, hcells, _⟩ := CellHasCells.proof d 1 (1 - |η|) A he hsA
  have hC : IsCorrector A (columns i f) := columns_corrector i f a hs hp hm hf hη
  have hχ := hcells.2.2.1 (columns i f) hC
  have hχstar := hcells.2.2.2.1 (columns i f) (by rw [ha]; exact hC)
  subst χ
  subst χstar
  refine ⟨f, H, hs, hp, hf, hcells, fun _ _ => rfl, ?_⟩
  intro k l
  change H k l = if k = l then (if k = i then a else 1) • 1 else 0
  rw [hcells.2.2.2.2.2.2.1]
  ext α β
  obtain rfl : α = 0 := Subsingleton.elim _ _
  obtain rfl : β = 0 := Subsingleton.elim _ _
  change average (fun y => flux A (fun z => affine l 0 z + columns i f l 0 z) k y 0) = _
  change average (fun y => flux (Kink.isotropic (fun y : Point d => scalar η (y i)))
    (fun z => affine l 0 z + columns i f l 0 z) k y 0) = _
  rw [column_flux i l k 0 f a hs hf (profile_pos hη)]
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  by_cases hkl : k = l
  · subst l
    by_cases hki : k = i
    · subst k
      simp [basis, average]
    · simpa [hki, Kink.profile, vec] using scalar_average i η
  · simp [hkl, average]



public theorem sine_moment {η : ℝ} (hη : |η| < 1) (hη₀ : η ≠ 0) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f 1)
    (hd : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s) :
    -(2 * Real.pi) * (∫ s in (0 : ℝ)..1, f s * Kink.sine s) =
      (1 - √(1 - η ^ 2)) / η := by
  let a := √(1 - η ^ 2)
  let c := Kink.cosine
  let q := fun s => a / scalar η s
  have cc : Continuous c := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have cs : Continuous Kink.sine := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have cq : Continuous q :=
    continuous_const.div (scalar_smooth η).continuous (fun s => (profile_pos hη s).ne')
  have cd (s : ℝ) : HasDerivAt c (-(2 * Real.pi) * Kink.sine s) s := by
    unfold c Kink.cosine Kink.sine
    convert (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul (2 * Real.pi)) using 1
    · rfl
    · simp only [mul_one]
      ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) hf.continuousOn cc.continuousOn (fun s _ => hd s) (fun s _ => cd s)
    ((cq.sub continuous_const).intervalIntegrable _ _)
    ((continuous_const.mul cs).intervalIntegrable _ _)
  have hf01 : f 1 = f 0 := by simpa using hper 0
  have hc0 : c 0 = 1 := by simp [c, Kink.cosine]
  have hc1 : c 1 = 1 := by simp [c, Kink.cosine]
  simp only [hf01, hc0, hc1, sub_self, zero_sub] at hparts
  have hcint : (∫ s in (0 : ℝ)..1, c s) = 0 := by
    rw [← (KinkCoordinateAverage.proof (0 : Fin 1) c cc).2]
    exact (KinkTrigAverage.proof 0).2.1
  have hqint : (∫ s in (0 : ℝ)..1, q s) = 1 := by
    simp_rw [q, div_eq_mul_inv, ← one_div (scalar η _)]
    rw [intervalIntegral.integral_const_mul, harmonic_integral hη]
    exact mul_inv_cancel₀ (effective_pos hη).ne'
  have hqint' : (∫ s in (0 : ℝ)..1, (q s - 1) * c s) = (a - 1) / η := by
    calc
      _ = ∫ s in (0 : ℝ)..1, (a - q s) / η - c s := by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp [q, c]
        field_simp [(profile_pos hη s).ne']
        unfold scalar
        ring
      _ = _ := by
        have hleft : IntervalIntegrable (fun s => (a - q s) / η) volume 0 1 :=
          ((continuous_const.sub cq).div_const η).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hleft (cc.intervalIntegrable _ _),
          intervalIntegral.integral_div,
          intervalIntegral.integral_sub intervalIntegrable_const (cq.intervalIntegrable _ _),
          hcint, hqint]
        simp
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ s in (0 : ℝ)..1, f s * (-(2 * Real.pi) * Kink.sine s) :=
      intervalIntegral.integral_congr fun s _ => by ring
    _ = _ := by rw [hparts, hqint']; ring

end BoundaryLayers.LaminateCells
