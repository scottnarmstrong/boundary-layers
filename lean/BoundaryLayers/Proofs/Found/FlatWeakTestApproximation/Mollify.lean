/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Full-space smoothing for PROOF §1.3, with the kernel of SLN L2100–2108. -/

open MeasureTheory Set Filter Metric Function ContinuousLinearMap
open scoped ContDiff Convolution ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers.FlatWeakTestApproximation

variable {d m : ℕ}

public def mollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ContDiffBump (0 : Point d)) (f : Point d → F) : Point d → F :=
  f ⋆[(lsmul ℝ ℝ (E := F)).flip, volume] b.normed volume

public theorem mollify_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mollify b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_right _ hf b.contDiff_normed

private theorem mollify_deriv {u : Field d m} {W : FluxField d m}
    (h : HasWeakGradientOn univ u W) (b : ContDiffBump (0 : Point d))
    (x : Point d) (i : Fin d) :
    derivCoord i (mollify b u) x = mollify b (fluxRow W i) x := by
  let k : Point d → ℝ := b.normed volume
  let L := (lsmul ℝ ℝ (E := Value m)).flip
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hu : LocallyIntegrable u volume := by
    have hm : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using h.1
    exact hm.locallyIntegrable (by norm_num)
  have hd := (hc.hasFDerivAt_convolution_right L hu (hk.of_le (by simp)) x).fderiv
  have hi : Integrable (fun y => L.precompR (Point d) (u y) (fderiv ℝ k (x - y))) :=
    (hc.fderiv ℝ).convolutionExists_right _ hu (hk.continuous_fderiv (by simp)) x
  change fderiv ℝ (u ⋆[L, volume] k) x (basis i) = _
  rw [hd, convolution_def, ContinuousLinearMap.integral_apply hi]
  change (∫ y, derivCoord i k (x - y) • u y) = ∫ y, k (x - y) • fluxRow W i y
  apply ext_inner_right ℝ
  intro z
  let ψ : Field d m := fun y => k (x - y) • z
  have hψ : ContDiff ℝ ∞ ψ := (hk.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hψs : tsupport ψ ⊆ closedBall x b.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : x - y ∈ support k := fun hz => hy (by simp [ψ, hz])
    rw [b.support_normed_eq, mem_ball_zero_iff] at hy'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hy'.le
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall x b.rOut).of_isClosed_subset isClosed_closure hψs
  have hneg (y : Point d) : derivCoord i ψ y = (-derivCoord i k (x - y)) • z := by
    have h₁ := ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))
    have h₂ := ((hk.differentiable (by simp) (x - y)).hasFDerivAt.comp y h₁)
    have h₃ := h₂.smul_const z
    change fderiv ℝ (fun y => (k ∘ (x - ·)) y • z) y (basis i) = _
    rw [h₃.fderiv]
    simp [derivCoord]
  have hW : LocallyIntegrable (fluxRow W i) volume := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d × Fin m)
    let A : Vec (Fin d × Fin m) →L[ℝ] Value m :=
      (EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun α => P (i, α))
    have hm : MemLp W 2 volume := by simpa only [Measure.restrict_univ] using h.2.1
    exact (A.comp_memLp' hm).locallyIntegrable (by norm_num)
  have hright : Integrable (fun y => k (x - y) • fluxRow W i y) :=
    hc.convolutionExists_right L hW hk.continuous x
  have hleft : Integrable (fun y => derivCoord i k (x - y) • u y) := by
    exact ((ContinuousLinearMap.apply ℝ (Value m) (basis i)).integrable_comp hi)
  have hw := (h.2.2 i ψ ⟨hψ, hψc, fun _ => subset_univ _⟩).2.2
  rw [Measure.restrict_univ] at hw
  simp only [hneg, ψ, real_inner_smul_right, neg_mul, integral_neg, neg_inj] at hw
  simp only [real_inner_comm z, ← integral_inner hleft, ← integral_inner hright]
  simpa only [real_inner_smul_right, real_inner_comm z] using hw

public theorem grad_mollify {u : Field d m} {W : FluxField d m}
    (h : HasWeakGradientOn univ u W) (b : ContDiffBump (0 : Point d)) :
    gradVec (mollify b u) = mollify b W := by
  funext x
  ext ⟨i, α⟩
  change derivCoord i (mollify b u) x α =
    (∫ y, b.normed volume (x - y) • W y) (i, α)
  rw [mollify_deriv h]
  change (∫ y, b.normed volume (x - y) • fluxRow W i y) α = _
  let L : Vec (Fin d × Fin m) →L[ℝ] ℝ →L[ℝ] Vec (Fin d × Fin m) := (lsmul ℝ ℝ).flip
  let P := EuclideanSpace.proj (𝕜 := ℝ) (i, α)
  have hW : MemLp W 2 volume := by simpa only [Measure.restrict_univ] using h.2.1
  have hInt : Integrable (fun y => b.normed volume (x - y) • W y) :=
    b.hasCompactSupport_normed.convolutionExists_right L
      (hW.locallyIntegrable (by norm_num)) b.continuous_normed x
  let A : Vec (Fin d × Fin m) →L[ℝ] Value m :=
    (EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (𝕜 := ℝ) (i, α))
  have hInt' : Integrable (fun y => b.normed volume (x - y) • fluxRow W i y) := by
    convert A.integrable_comp hInt using 1
    ext y β
    rfl
  exact ((EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hInt').symm.trans
    (P.integral_comp_comm hInt)

public theorem tsupport_mollify_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    {S T : Set (Point d)} (hf : support f ⊆ S) (hT : IsClosed T)
    (hST : ∀ y ∈ S, ∀ z ∈ ball (0 : Point d) b.rOut, y + z ∈ T) :
    tsupport (mollify b f) ⊆ T := by
  apply closure_minimal _ hT
  intro x hx
  by_contra hxT
  apply hx
  change (∫ y, b.normed volume (x - y) • f y) = 0
  rw [show (fun y => b.normed volume (x - y) • f y) = (fun _ => 0) from funext fun y => ?_,
    integral_zero]
  by_cases hy : y ∈ support f
  · have hz : x - y ∉ ball (0 : Point d) b.rOut := fun hz => hxT (by
      simpa using hST y (hf hy) (x - y) hz)
    rw [← b.support_normed_eq (μ := volume)] at hz
    simp [notMem_support.mp hz]
  · simp [notMem_support.mp hy]

private theorem kernel_jensen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    (hf : MemLp f 2 volume) (x : Point d) :
    ‖mollify b f x‖ ^ 2 ≤
      (∫ y, b.normed volume (x - y) * ‖f y‖ ^ 2) := by
  let k : Point d → ℝ := b.normed volume
  let ρ : Point d → ℝ≥0 := fun y => Real.toNNReal (k (x - y))
  have hρ : Measurable ρ := (b.continuous_normed.comp (continuous_const.sub continuous_id)).measurable.real_toNNReal
  have hρk (y : Point d) : (ρ y : ℝ) = k (x - y) :=
    Real.coe_toNNReal _ (b.nonneg_normed _)
  let ν := (volume : Measure (Point d)).withDensity (fun y => (ρ y : ℝ≥0∞))
  have hk1 : Integrable (fun y => k (x - y)) :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable b.integrable_normed
  have : IsProbabilityMeasure ν := by
    constructor
    have hρ' (y : Point d) : (ρ y : ℝ≥0∞) = ENNReal.ofReal (k (x - y)) := by
      rw [← hρk y]
      exact ENNReal.ofReal_coe_nnreal.symm
    change (volume.withDensity fun y => (ρ y : ℝ≥0∞)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hρ']
    rw [← ofReal_integral_eq_lintegral_ofReal hk1 (ae_of_all _ fun y => b.nonneg_normed (x - y))]
    change ENNReal.ofReal (∫ y, b.normed volume (x - y)) = 1
    rw [integral_sub_left_eq_self, b.integral_normed, ENNReal.ofReal_one]
  have hconvert {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      [CompleteSpace G] (g : Point d → G) :
      (∫ y, g y ∂ν) = ∫ y, k (x - y) • g y := by
    rw [integral_withDensity_eq_integral_smul hρ]
    simp only [NNReal.smul_def, hρk]
  have hfi : Integrable f ν := by
    apply (integrable_withDensity_iff_integrable_smul hρ).2
    simp only [NNReal.smul_def, hρk]
    exact b.hasCompactSupport_normed.convolutionExists_right ((lsmul ℝ ℝ (E := F)).flip)
      (hf.locallyIntegrable (by norm_num)) b.continuous_normed x
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hsi : Integrable (fun y => ‖f y‖ ^ 2) ν := by
    apply (integrable_withDensity_iff_integrable_smul hρ).2
    simp only [NNReal.smul_def, hρk, smul_eq_mul]
    exact b.hasCompactSupport_normed.convolutionExists_right ((lsmul ℝ ℝ (E := ℝ)).flip)
      hs.locallyIntegrable b.continuous_normed x
  have hcv : ConvexOn ℝ (univ : Set F) (fun z => ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    calc
      ‖s • a + t • b‖ ^ 2 ≤ (s * ‖a‖ + t * ‖b‖) ^ 2 := by
        gcongr
        simpa only [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] using
          norm_add_le (s • a) (t • b)
      _ ≤ s • (‖a‖ ^ 2) + t • (‖b‖ ^ 2) :=
        (convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg a) (norm_nonneg b) hs ht hst
  have hj := hcv.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hfi hsi
  have h₁ := hconvert (G := F) f
  have h₂ := hconvert (G := ℝ) (fun y => ‖f y‖ ^ 2)
  rw [h₁, h₂] at hj
  exact hj

private theorem mollify_contract {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (b : ContDiffBump (0 : Point d)) {f : Point d → F}
    (hf : MemLp f 2 volume) :
    MemLp (mollify b f) 2 volume ∧ lpNorm (mollify b f) 2 volume ≤ lpNorm f 2 volume := by
  let g := fun y => ‖f y‖ ^ 2
  let L := (lsmul ℝ ℝ (E := ℝ)).flip
  let k : Point d → ℝ := b.normed volume
  let G := g ⋆[L, volume] k
  have hg : Integrable g := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hG : Integrable G := hg.integrable_convolution L b.integrable_normed
  have hGI : (∫ x, G x) = ∫ x, g x := by
    rw [integral_convolution L hg b.integrable_normed, b.integral_normed]
    exact one_mul _
  have hmeas : AEStronglyMeasurable (mollify b f) volume := (mollify_smooth b (hf.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable
  have hb (x : Point d) : ‖mollify b f x‖ ^ 2 ≤ G x := kernel_jensen b hf x
  have hi : Integrable (fun x => ‖mollify b f x‖ ^ 2) :=
    hG.mono' (hmeas.norm.pow 2) (ae_of_all _ fun x => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb x)
  have hle := integral_mono hi hG hb
  rw [hGI] at hle
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 hi, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hmeas,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hle (by positivity)

private theorem mollify_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (b : ContDiffBump (0 : Point d)) {f g : Point d → F}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    mollify b (f - g) = mollify b f - mollify b g := by
  funext x
  let L := (lsmul ℝ ℝ (E := F)).flip
  have h {k : Point d → F} (hk : MemLp k 2 volume) :
      Integrable (fun y => b.normed volume (x - y) • k y) :=
    b.hasCompactSupport_normed.convolutionExists_right L
      (hk.locallyIntegrable (by norm_num)) b.continuous_normed x
  change (∫ y, b.normed volume (x - y) • (f y - g y)) =
    (∫ y, b.normed volume (x - y) • f y) - ∫ y, b.normed volume (x - y) • g y
  simp_rw [smul_sub]
  exact integral_sub (h hf) (h hg)

public theorem mollify_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ContDiffBump (0 : Point d)) (a : Point d) (f : Point d → F) (x : Point d) :
    mollify b (fun y => f (y - a)) x = mollify b f (x - a) := by
  rw [mollify, convolution_eq_swap, mollify, convolution_eq_swap]
  simp only [sub_right_comm]

private theorem lpNorm_translate {F : Type*} [NormedAddCommGroup F]
    (a : Point d) {f : Point d → F} (hf : MemLp f 2 volume) :
    MemLp (fun x => f (x - a)) 2 volume ∧
      lpNorm (fun x => f (x - a)) 2 volume = lpNorm f 2 volume := by
  have h := measurePreserving_add_right (volume : Measure (Point d)) (-a)
  simpa only [Function.comp_def, ← sub_eq_add_neg, ← toReal_eLpNorm] using
    And.intro (hf.comp_measurePreserving h)
      (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (p := 2) hf.aestronglyMeasurable h))

private theorem lpNorm_restrict_le {F : Type*} [NormedAddCommGroup F]
    {μ : Measure (Point d)} (hμ : μ ≤ volume) {f : Point d → F} (hf : MemLp f 2 volume) :
    lpNorm f 2 μ ≤ lpNorm f 2 volume :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hμ)

private theorem translated_mollify_error {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : Point d → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (b : ContDiffBump (0 : Point d)) (a : Point d) {μ : Measure (Point d)} (hμ : μ ≤ volume) :
    lpNorm ((fun x => mollify b f (x - a)) - f) 2 μ ≤
      2 * lpNorm (f - g) 2 volume + lpNorm ((fun x => mollify b g (x - a)) - g) 2 μ := by
  let F₀ := fun x => mollify b f (x - a)
  let G₀ := fun x => mollify b g (x - a)
  have hF := lpNorm_translate a (mollify_contract b hf).1
  have hG := lpNorm_translate a (mollify_contract b hg).1
  have hFG : lpNorm (F₀ - G₀) 2 μ ≤ lpNorm (f - g) 2 volume := by
    have h := mollify_contract b (hf.sub hg)
    have ha := lpNorm_translate a h.1
    have he : F₀ - G₀ = fun x => mollify b (f - g) (x - a) := by
      funext x
      simp only [mollify_sub b hf hg]
      rfl
    rw [he]
    exact (lpNorm_restrict_le hμ ha.1).trans (ha.2.trans_le h.2)
  have h₁ := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
    (hF.1.mono_measure hμ) (hG.1.mono_measure hμ) (by norm_num)
      (h := f)
  have h₂ := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
    (hG.1.mono_measure hμ) (hg.mono_measure hμ) (by norm_num)
      (h := f)
  have h₃ := (lpNorm_sub_comm g f (p := 2) (μ := μ)).trans_le (lpNorm_restrict_le hμ (hf.sub hg))
  change lpNorm (F₀ - f) 2 μ ≤ _
  linarith only [h₁, h₂, h₃, hFG]

private theorem smooth_reference_error {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Point d → F} (hg : Continuous g) (hc : HasCompactSupport g)
    (b : ℕ → ContDiffBump (0 : Point d)) (a : ℕ → Point d)
    (ha : Tendsto (fun n => (b n).rOut + ‖a n‖) atTop (𝓝 0))
    (μ : Measure (Point d)) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, lpNorm ((fun x => mollify (b n) g (x - a n)) - g) 2 μ ≤ ε := by
  let M := lpNorm (fun _ : Point d => (1 : ℝ)) 2 μ
  have hM : 0 ≤ M := lpNorm_nonneg
  let e := ε / (1 + M)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg) e he
  filter_upwards [ha.eventually (gt_mem_nhds hδ)] with n hn
  have hpt (x : Point d) : ‖mollify (b n) g (x - a n) - g x‖ ≤ e := by
    rw [← dist_eq_norm]
    change dist ((g ⋆[(lsmul ℝ ℝ (E := F)).flip, volume] (b n).normed volume) (x - a n)) _ ≤ _
    rw [← convolution_flip]
    apply dist_convolution_le he.le
      (by rw [(b n).support_normed_eq])
      (b n).nonneg_normed (b n).integral_normed hg.aestronglyMeasurable
    intro y hy
    apply (hdist (a := y) (b := x) ?_).le
    calc
      dist y x ≤ dist y (x - a n) + dist (x - a n) x := dist_triangle _ _ _
      _ < δ := by
        have h := mem_ball.mp hy
        have hax : dist (x - a n) x = ‖a n‖ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        rw [hax]
        exact lt_trans (add_lt_add_left h ‖a n‖) hn
  calc
    _ ≤ lpNorm (fun _ : Point d => e) 2 μ := lpNorm_mono_real (memLp_const e) hpt
    _ = e * M := by
      simpa only [M, Pi.smul_def, smul_eq_mul, mul_one, coe_nnnorm, abs_of_pos he, Real.norm_eq_abs] using
        lpNorm_const_smul (p := 2) e (fun _ : Point d => (1 : ℝ)) μ
    _ ≤ ε := by
      dsimp [e]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + M)]
      nlinarith [hε.le]

public theorem translated_mollify_tendsto {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Point d → F} (hf : MemLp f 2 volume)
    (b : ℕ → ContDiffBump (0 : Point d)) (a : ℕ → Point d)
    (ha : Tendsto (fun n => (b n).rOut + ‖a n‖) atTop (𝓝 0))
    (μ : Measure (Point d)) [IsFiniteMeasure μ] (hμ : μ ≤ volume) :
    Tendsto (fun n => lpNorm ((fun x => mollify (b n) f (x - a n)) - f) 2 μ)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₀ : 0 < ε / 4 := by positivity
  obtain ⟨g, hgc, herr, hgs, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.ofReal_ne_zero_iff.mpr h₀)
  have herr' : lpNorm (f - g) 2 volume ≤ ε / 4 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal h₀.le] using h
  filter_upwards [smooth_reference_error hgs hgc b a ha μ h₀] with n hn
  have hb := translated_mollify_error hf hgm (b n) (a n) hμ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]
  linarith

end BoundaryLayers.FlatWeakTestApproximation
