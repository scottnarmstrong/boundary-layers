/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Sobolev
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Whole-space regularization as in SLN L2100–2126 and the compact-support
embedding used in PROOF §1.3 and SZ17 L1359–1365. -/

noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ContDiff ENNReal Topology Convolution

namespace BoundaryLayers

variable {d m : ℕ}

private theorem coordinate_line_bound (f : Field d m) (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) (x : Fin d → ℝ) (i : Fin d) :
    ‖f (vec x)‖ₑ ≤ ∫⁻ t : ℝ, ‖derivCoord i f (vec (update x i t))‖ₑ := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  change ‖f (e x)‖ₑ ≤ _
  have hs : ContDiff ℝ 1 (f ∘ e ∘ update x i) :=
    hf.comp (e.contDiff.comp (contDiff_update 1 x i))
  have hc : HasCompactSupport (f ∘ e ∘ update x i) :=
    (hk.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding).comp_isClosedEmbedding
      (isClosedEmbedding_update x i)
  have hline (t : ℝ) : HasDerivAt (f ∘ e ∘ update x i)
      (derivCoord i f (vec (update x i t))) t := by
    have he : e (Pi.single i 1) = basis i := by
      ext j
      simp [e, basis]
    have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)
    change HasDerivAt _ (fderiv ℝ f (e (update x i t)) (basis i)) t
    rw [← he]
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
  calc
    ‖f (e x)‖ₑ ≤ ∫⁻ t in Iic (x i), ‖deriv (f ∘ e ∘ update x i) t‖ₑ := by
      simpa only [Function.comp_apply, update_eq_self] using hc.enorm_le_lintegral_Ici_deriv hs (x i)
    _ ≤ ∫⁻ t : ℝ, ‖derivCoord i f (vec (update x i t))‖ₑ := by
      simp_rw [fun t => (hline t).deriv]
      exact lintegral_mono' Measure.restrict_le_self le_rfl

private theorem mixed_marginal_bound (s : Finset (Fin d)) :
    ∃ w : List (Fin d), w.length = s.card ∧
      ∀ (F : List (Fin d) → Field d m), (∀ l, ContDiff ℝ ∞ (F l)) →
        (∀ l, HasCompactSupport (F l)) →
        (∀ i l, derivCoord i (F l) = F (i :: l)) →
        ∀ l x, ‖F l (vec x)‖ₑ ≤
          (∫⋯∫⁻_s, (fun y => ‖F (w ++ l) (vec y)‖ₑ) ∂(fun _ => volume)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], rfl, fun F _ _ _ l x => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w, hw, hF⟩ := ih
    refine ⟨w ++ [i], by simp [hw, hi], ?_⟩
    intro F hs hc hd l x
    rw [lmarginal_insert _ ?_ hi x]
    · refine (coordinate_line_bound (F l) ((hs l).of_le (by simp)) (hc l) x i).trans ?_
      simp only [hd, List.append_assoc, List.singleton_append]
      exact lintegral_mono (fun t => hF F hs hc hd (i :: l) (update x i t))
    · exact ((hs _).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous).enorm.measurable


private def mollify (ρ : Point d → ℝ) (f : Field d m) : Field d m :=
  ρ ⋆[lsmul ℝ ℝ, volume] f

private theorem mollify_weak_coord {ρ : Point d → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {u : Field d m} {W : FluxField d m} (hw : HasWeakGradientOn univ u W)
    (i : Fin d) (hW : MemLp (fluxRow W i) 2 volume) : derivCoord i (mollify ρ u) = mollify ρ (fluxRow W i) := by
  ext1 x
  let L : ℝ →L[ℝ] Value m →L[ℝ] Value m := lsmul ℝ ℝ
  have hu : MemLp u 2 volume := by simpa using hw.1
  have huLoc := hu.locallyIntegrable (by norm_num)
  have hh := hc.hasFDerivAt_convolution_left (μ := volume) L
    (hρ.of_le (by simp)) huLoc x
  let hEval : (Point d →L[ℝ] Value m) →L[ℝ] Value m :=
    ContinuousLinearMap.apply ℝ (Value m) (basis i)
  have hi := (hc.fderiv ℝ).convolutionExists_right (μ := volume) (L.precompL _).flip
    huLoc (hρ.continuous_fderiv (by simp)) x
  change fderiv ℝ (ρ ⋆[L, volume] u) x (basis i) = _
  rw [hh.fderiv, convolution_eq_swap]
  have hInt : Integrable (fun t => L.precompL (Point d) (fderiv ℝ ρ (x - t)) (u t)) := hi.integrable
  rw [ContinuousLinearMap.integral_apply hInt (basis i), mollify, convolution_lsmul_swap]
  ext α
  let φ : Field d m := fun t => ρ (x - t) • basis α
  have hφdiff : ContDiff ℝ ∞ φ :=
    (hρ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hφc : HasCompactSupport φ := by
    have he : Isometry (fun t : Point d => x - t) := by
      intro a b
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      rw [show x - a - (x - b) = -(a - b) by abel, norm_neg]
    exact (hc.comp_isClosedEmbedding he.isClosedEmbedding).smul_right
  have hφ : EnergyTest .dirichlet (univ : Set (Point d)) φ :=
    ⟨hφdiff, hφc, fun _ => subset_univ _⟩
  have hD (t : Point d) : derivCoord i φ t = -(derivCoord i ρ (x - t) • basis α) := by
    have hm : HasFDerivAt (fun y : Point d => x - y) (0 - ContinuousLinearMap.id ℝ _) t :=
      (hasFDerivAt_const x t).sub (hasFDerivAt_id t)
    have hd := ((hρ.differentiable (by simp) (x - t)).hasFDerivAt.comp t hm).smul_const (basis α)
    rw [derivCoord]
    change fderiv ℝ (fun y => (ρ ∘ fun z => x - z) y • basis α) t (basis i) = _
    rw [hd.fderiv]
    simp [derivCoord]
  have hpair := (hw.2.2 i φ hφ)
  simp only [Measure.restrict_univ] at hpair
  have eq := hpair.2.2
  simp only [hD, inner_neg_right, integral_neg, neg_inj] at eq
  have hcoord (v : Value m) : inner ℝ (basis α) v = v α := by
    rw [basis, EuclideanSpace.inner_single_left]
    simp
  suffices h : inner ℝ (basis α)
      (∫ t, hEval (L.precompL (Point d) (fderiv ℝ ρ (x - t)) (u t))) =
      inner ℝ (basis α) (∫ t, ρ (x - t) • fluxRow W i t) by
    simpa only [hcoord, hEval, apply_apply] using h
  let Lα : Value m →L[ℝ] ℝ := innerSL ℝ (basis α)
  change Lα _ = Lα _
  have hright := hc.convolutionExists_right (μ := volume) L.flip
    (hW.locallyIntegrable (by norm_num)) hρ.continuous x
  have hrightInt : Integrable (fun t => ρ (x - t) • fluxRow W i t) := hright.integrable
  rw [← Lα.integral_comp_comm (hEval.integrable_comp hInt), ← Lα.integral_comp_comm hrightInt]
  calc
    _ = ∫ t, inner ℝ (u t) (derivCoord i ρ (x - t) • basis α) := by
      congr 1
      ext t
      simp [Lα, hEval, L, derivCoord, real_inner_smul_right]
      rw [real_inner_comm (basis α)]; simp
    _ = _ := eq.trans (by
      congr 1
      ext t
      simp [Lα, φ, real_inner_smul_right]
      rw [real_inner_comm (basis α)]; simp)


private def kernel (d n : ℕ) : ContDiffBump (0 : Point d) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private theorem kernel_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Point d → F} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, Tendsto (fun n => ((kernel d n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
      atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) _ _ hf
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall fun n => by dsimp [kernel]; linarith

private theorem mollify_integral_bound {ρ : Point d → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hp : ∀ x, 0 ≤ ρ x) (hunit : ∫ x, ρ x = 1)
    {f : Field d m} (hf : Integrable f) :
    (∫ x, ‖mollify ρ f x‖) ≤ ∫ x, ‖f x‖ := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hρi := hρ.integrable_of_hasCompactSupport (μ := volume) hc
  have hw := hρi.integrable_convolution L hf.norm
  calc
    (∫ x, ‖mollify ρ f x‖) ≤ ∫ x, (ρ ⋆[L, volume] (fun t => ‖f t‖)) x := by
      apply integral_mono (hρi.integrable_convolution (lsmul ℝ ℝ) hf).norm hw
      intro x
      calc
        ‖mollify ρ f x‖ ≤ ∫ t, ‖ρ t • f (x - t)‖ :=
          norm_integral_le_integral_norm _
        _ = (ρ ⋆[L, volume] (fun t => ‖f t‖)) x := by
          simp [convolution_lsmul, L, norm_smul, Real.norm_of_nonneg (hp _)]
    _ = ∫ x, ‖f x‖ := by rw [integral_convolution L hρi hf.norm, hunit]; simp [L]

private theorem mollify_tendsto_integral_norm {f : Field d m} (hf : Integrable f) :
    Tendsto (fun n => ∫ x, ‖mollify ((kernel d n).normed volume) f x - f x‖)
      atTop (𝓝 0) := by
  let ρ := fun n => (kernel d n).normed (volume : Measure (Point d))
  let A := fun n => ρ n ⋆[lsmul ℝ ℝ, volume] (fun t => ‖f t‖)
  let E := fun n x => ‖mollify (ρ n) f x - f x‖
  let H := fun x => 2 * ‖f x‖
  let B := fun n x => min (A n x + ‖f x‖ - E n x) (H x)
  have hρ (n : ℕ) : Integrable (ρ n) :=
    (kernel d n).continuous_normed.integrable_of_hasCompactSupport (kernel d n).hasCompactSupport_normed
  have hA (n : ℕ) : Integrable (A n) := (hρ n).integrable_convolution _ hf.norm
  have hE (n : ℕ) : Integrable (E n) :=
    (((hρ n).integrable_convolution (lsmul ℝ ℝ) hf).sub hf).norm
  have hH : Integrable H := hf.norm.const_mul _
  have hmajor (n : ℕ) (x : Point d) : E n x ≤ A n x + ‖f x‖ := by
    apply (norm_sub_le _ _).trans
    gcongr
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [A, convolution_lsmul, norm_smul, Real.norm_of_nonneg ((kernel d n).nonneg_normed _), ρ]
  have hBn (n : ℕ) (x : Point d) : 0 ≤ B n x :=
    le_min (sub_nonneg.mpr (hmajor n x)) (by positivity)
  have hB (n : ℕ) : Integrable (B n) := by
    refine hH.mono (((((hA n).add hf.norm).sub (hE n)).aestronglyMeasurable.aemeasurable.min
      hH.aestronglyMeasurable.aemeasurable).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hBn n x), Real.norm_of_nonneg (by positivity : 0 ≤ H x)]
    exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ x, B n x) atTop (𝓝 (∫ x, H x)) := by
    apply tendsto_integral_of_dominated_convergence H (fun n => (hB n).aestronglyMeasurable) hH
    · exact fun n => Eventually.of_forall fun x => by
        have hn : 0 ≤ B n x := le_min (sub_nonneg.mpr (hmajor n x)) (by positivity)
        rw [Real.norm_of_nonneg hn]
        exact min_le_right _ _
    · filter_upwards [kernel_tendsto hf.locallyIntegrable,
        kernel_tendsto hf.norm.locallyIntegrable] with x hx hAx
      have hEx : Tendsto (fun n => E n x) atTop (𝓝 0) := by
        simpa [E, mollify, ρ] using (hx.sub (tendsto_const_nhds (x := f x))).norm
      simpa [B, H, A, ρ, two_mul] using ((hAx.add_const ‖f x‖).sub hEx).min
        (tendsto_const_nhds (x := H x))
  have hupper (n : ℕ) : (∫ x, E n x) ≤ (∫ x, H x) - ∫ x, B n x := by
    have hsum : (∫ x, E n x + B n x) ≤ ∫ x, A n x + ‖f x‖ := integral_mono ((hE n).add (hB n)) ((hA n).add hf.norm)
      (fun x => by
        have hb : B n x ≤ A n x + ‖f x‖ - E n x := min_le_left _ _
        linarith)
    rw [integral_add (hE n) (hB n), integral_add (hA n) hf.norm] at hsum
    have hAn : (∫ x, A n x) = ∫ x, ‖f x‖ := by
      dsimp [A]
      rw [integral_convolution _ (hρ n) hf.norm, (kernel d n).integral_normed]
      simp
    rw [hAn] at hsum
    rw [show (∫ x, H x) = 2 * ∫ x, ‖f x‖ from integral_const_mul _ _]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => integral_nonneg fun _ => norm_nonneg _) hupper
  simpa using (tendsto_const_nhds (x := ∫ x, H x)).sub hlim


private theorem supported_l1 {R : ℝ} {f : Field d m}
    (hf : MemLp f 2 volume) (hzero : f =ᵐ[volume.restrict (Metric.closedBall 0 R)ᶜ] 0) :
    Integrable f ∧ (∫ x, ‖f x‖) ≤
      (volume (Metric.closedBall (0 : Point d) R)).toReal ^ (1 / 2 : ℝ) * normLp 2 volume f := by
  let K : Set (Point d) := Metric.closedBall 0 R
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hfin : volume K ≠ (⊤ : ℝ≥0∞) := (isCompact_closedBall _ _).measure_ne_top
  have heq : K.indicator f =ᵐ[volume] f := by
    filter_upwards [(ae_restrict_iff' hK.compl).mp hzero] with x hx
    by_cases h : x ∈ K
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hx h, Pi.zero_apply]
  have hI : MemLp (K.indicator f) 2 volume := MemLp.ae_eq heq.symm hf
  have h1 := hI.mono_exponent_of_measure_support_ne_top
    (fun x hx => indicator_of_notMem hx f) hfin (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h1f : MemLp f 1 volume := MemLp.ae_eq heq h1
  refine ⟨memLp_one_iff_integrable.mp h1f, ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf.restrict K).aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ← eLpNorm_indicator_eq_eLpNorm_restrict hK,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hK, eLpNorm_congr_ae heq, eLpNorm_congr_ae heq] at h
  rw [show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at h
  have hR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)) h
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, normLp]
  simpa [exponent, lpNorm, hf.aestronglyMeasurable, ENNReal.toReal_mul, ENNReal.toReal_rpow,
    mul_comm] using hR

private theorem mollify_hasCompactSupport {ρ : Point d → ℝ} (hc : HasCompactSupport ρ)
    {R : ℝ} {f : Field d m}
    (hzero : f =ᵐ[volume.restrict (Metric.closedBall 0 R)ᶜ] 0) :
    HasCompactSupport (mollify ρ f) := by
  let K : Set (Point d) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have heq : K.indicator f =ᵐ[volume] f := by
    filter_upwards [(ae_restrict_iff' hK.isClosed.measurableSet.compl).mp hzero] with x hx
    by_cases h : x ∈ K
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hx h, Pi.zero_apply]
  have hKf : HasCompactSupport (K.indicator f) :=
    HasCompactSupport.intro hK fun x hx => indicator_of_notMem hx _
  have he := convolution_congr (L := lsmul ℝ ℝ (E := Value m)) (μ := volume)
    (ae_eq_refl ρ) heq
  rw [mollify, ← he]
  exact hc.convolution (lsmul ℝ ℝ) hKf

private def smoothJet (f : Field d m) : List (Fin d) → Field d m
  | [] => f
  | i :: l => derivCoord i (smoothJet f l)

private theorem smoothJet_smooth {f : Field d m} (hf : ContDiff ℝ ∞ f) :
    ∀ l, ContDiff ℝ ∞ (smoothJet f l)
  | [] => hf
  | i :: l => ((smoothJet_smooth hf l).fderiv_right (by simp)).clm_apply contDiff_const

private theorem smoothJet_compact {f : Field d m} (hf : HasCompactSupport f) :
    ∀ l, HasCompactSupport (smoothJet f l)
  | [] => hf
  | i :: l => (smoothJet_compact hf l).fderiv_apply ℝ (basis i)

private theorem smoothJet_mollify {k : ℕ} {J : List (Fin d) → Field d m}
    (hj : HasWeakJet k univ (J []) J) {ρ : Point d → ℝ}
    (hs : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ∀ l, l.length ≤ k → smoothJet (mollify ρ (J [])) l = mollify ρ (J l) := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons i l ih =>
    intro h
    have hl : l.length < k := by simpa using h
    have hw := hj.2.2 l hl
    have hr : fluxRow (fun x => vec fun (i, α) => J (i :: l) x α) i = J (i :: l) := by
      funext x
      ext α
      rfl
    have hMem : MemLp (J (i :: l)) 2 volume := by simpa using hj.2.1 (i :: l) h
    rw [smoothJet, ih hl.le, mollify_weak_coord hs hc hw i (hr ▸ hMem), hr]

private theorem mixed_ftc :
    ∃ w : List (Fin d), w.length = d ∧
      ∀ {f : Field d m}, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ l x, ‖smoothJet f l x‖ ≤ ∫ y, ‖smoothJet f (w ++ l) y‖ := by
  obtain ⟨w, hw, hf⟩ := mixed_marginal_bound (d := d) (m := m) Finset.univ
  refine ⟨w, by simpa using hw, ?_⟩
  intro f hs hc l x
  have hm := hf (smoothJet f) (smoothJet_smooth hs) (smoothJet_compact hc)
    (fun _ _ => rfl) l x.ofLp
  simp only [lmarginal_univ, ← volume_pi] at hm
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hme : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  rw [show (∫⁻ y : Fin d → ℝ, ‖smoothJet f (w ++ l) (vec y)‖ₑ) =
      ∫⁻ y : Point d, ‖smoothJet f (w ++ l) y‖ₑ from
    hme.lintegral_comp_emb e.measurableEmbedding (fun y => ‖smoothJet f (w ++ l) y‖ₑ)] at hm
  have hi := ((smoothJet_smooth hs (w ++ l)).continuous.integrable_of_hasCompactSupport
    (μ := volume) (smoothJet_compact hc (w ++ l)))
  rw [integral_norm_eq_lintegral_enorm ((smoothJet_smooth hs _).continuous.aestronglyMeasurable)]
  exact ENNReal.toReal_mono (by
    exact (hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral).ne) hm


private theorem uniform_limit {F : ℕ → Field d m}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N, ∀ x, dist (F a x) (F b x) < ε) :
    ∃ V : Field d m, TendstoUniformly F V atTop := by
  have hc (x : Point d) : CauchySeq (fun n => F n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun a ha b hb => hN a ha b hb x⟩
  choose V hV using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨V, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn x
  have hlim := ((continuous_id.dist (continuous_const (y := F n x))).tendsto (V x)).comp (hV x)
  have hle := le_of_tendsto hlim ((eventually_ge_atTop N).mono fun a ha => (hN a ha n hn x).le)
  exact lt_of_le_of_lt hle (by linarith)

private def assemble : (Fin d → Value m) →L[ℝ] (Point d →L[ℝ] Value m) :=
  ∑ i : Fin d, (smulRightL ℝ (Point d) (Value m) (EuclideanSpace.proj i)).comp
    (ContinuousLinearMap.proj i)

private theorem assemble_apply (v : Fin d → Value m) (x : Point d) :
    assemble v x = ∑ i, x i • v i := by
  simp [assemble, sum_apply, EuclideanSpace.proj]

private theorem fderiv_assemble (f : Field d m) (x : Point d) :
    fderiv ℝ f x = assemble (fun i => derivCoord i f x) := by
  ext1 y
  have he : (∑ i, y i • basis i) = y := by
    simpa [basis] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y
  rw [assemble_apply]
  nth_rw 1 [← he]
  simp only [map_sum, map_smul, derivCoord]

private theorem uniform_derivatives {F : ℕ → List (Fin d) → Field d m}
    {V : List (Fin d) → Field d m} {w : List (Fin d)}
    (hu : TendstoUniformly (fun n => F n w) (V w) atTop)
    (hui : ∀ i, TendstoUniformly (fun n => F n (i :: w)) (V (i :: w)) atTop)
    (hd : ∀ n i, derivCoord i (F n w) = F n (i :: w))
    (hs : ∀ n, Differentiable ℝ (F n w)) :
    ∀ x, HasFDerivAt (V w) (assemble (fun i => V (i :: w) x)) x := by
  have ht : TendstoUniformly (fun n x i => F n (i :: w) x) (fun x i => V (i :: w) x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hi : ∀ᶠ n in atTop, ∀ i, ∀ x, dist (V (i :: w) x) (F n (i :: w) x) < ε :=
      eventually_all.mpr fun i => Metric.tendstoUniformly_iff.mp (hui i) ε hε
    exact hi.mono fun n hn x => (dist_pi_lt_iff hε).mpr fun i => hn i x
  apply hasFDerivAt_of_tendstoUniformly (assemble.uniformContinuous.comp_tendstoUniformly ht)
    (fun n x => ?_) hu.tendsto_at
  have h := (hs n x).hasFDerivAt
  rwa [fderiv_assemble, show (fun i => derivCoord i (F n w) x) =
    (fun i => F n (i :: w) x) from funext fun i => congrFun (hd n i) x] at h

private theorem limit_smooth {V : List (Fin d) → Field d m} {j : ℕ}
    (hc : ∀ w, w.length ≤ j → Continuous (V w))
    (hd : ∀ w, w.length < j → ∀ x, HasFDerivAt (V w) (assemble (fun i => V (i :: w) x)) x) :
    ∀ a w, a + w.length ≤ j → ContDiff ℝ (a : ℕ∞ω) (V w) := by
  intro a
  induction a with
  | zero =>
    intro w hw
    exact contDiff_zero.mpr (hc w (by simpa using hw))
  | succ a ih =>
    intro w hw
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hd w (by omega) x).differentiableAt, by simp, fun y => ?_⟩
    have he : (fun x => fderiv ℝ (V w) x y) = fun x => ∑ i, y i • V (i :: w) x := by
      funext x
      rw [(hd w (by omega) x).fderiv, assemble_apply]
    rw [he]
    exact ContDiff.sum fun i _ => (ih (i :: w) (by simp; omega)).const_smul (y i)

private theorem limit_bound {V : List (Fin d) → Field d m} {j : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ a w, a + w.length ≤ j → ContDiff ℝ (a : ℕ∞ω) (V w))
    (hd : ∀ w, w.length < j → ∀ x, HasFDerivAt (V w) (assemble (fun i => V (i :: w) x)) x)
    (hb : ∀ w, w.length ≤ j → ∀ x, ‖V w x‖ ≤ M) :
    ∀ a w, a + w.length ≤ j → ∀ x,
      ‖iteratedFDeriv ℝ a (V w) x‖ ≤ ((d : ℝ) + 1) ^ a * M := by
  intro a
  induction a with
  | zero =>
    intro w hw x
    simpa using hb w (by simpa using hw) x
  | succ a ih =>
    intro w hw x
    have hnon : 0 ≤ ((d : ℝ) + 1) ^ a * M := by positivity
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro z
    rw [iteratedFDeriv_succ_apply_right]
    have hs : ContDiff ℝ (a : ℕ∞ω) (fderiv ℝ (V w)) :=
      (hc (a + 1) w hw).fderiv_right (by push_cast; exact le_rfl)
    rw [← iteratedFDeriv_clm_apply_const_apply hs (le_rfl : (a : ℕ∞ω) ≤ a)]
    have he : (fun y => fderiv ℝ (V w) y (z (Fin.last a))) =
        fun y => ∑ i, z (Fin.last a) i • V (i :: w) y := by
      funext y
      rw [(hd w (by omega) y).fderiv, assemble_apply]
    rw [he, iteratedFDeriv_fun_sum_apply]
    · simp only [_root_.sum_apply]
      have hsm (i : Fin d) : ContDiffAt ℝ (a : ℕ∞ω) (V (i :: w)) x :=
        (hc a (i :: w) (by simp; omega)).contDiffAt
      simp_rw [iteratedFDeriv_const_smul_apply' (hsm _), _root_.smul_apply]
      calc
        ‖∑ i, z (Fin.last a) i • iteratedFDeriv ℝ a (V (i :: w)) x (Fin.init z)‖ ≤
            ∑ i, ‖z (Fin.last a) i • iteratedFDeriv ℝ a (V (i :: w)) x (Fin.init z)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ‖z (Fin.last a)‖ * (((d : ℝ) + 1) ^ a * M *
              ∏ b : Fin a, ‖Fin.init z b‖) := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul]
          gcongr
          · exact PiLp.norm_apply_le (z (Fin.last a)) i
          · exact ((iteratedFDeriv ℝ a (V (i :: w)) x).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (ih (i :: w) (by simp; omega) x) (by positivity))
        _ ≤ ((d : ℝ) + 1) ^ (a + 1) * M * ∏ i, ‖z i‖ := by
          rw [Fin.prod_univ_castSucc, pow_succ]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [Fin.init_def]
          calc
            _ ≤ ((d : ℝ) + 1) * (‖z (Fin.last a)‖ * (((d : ℝ) + 1) ^ a * M *
                ∏ b : Fin a, ‖z b.castSucc‖)) := by gcongr; linarith
            _ = _ := by ring
    · exact fun i _ => ((hc a (i :: w) (by simp; omega)).const_smul
        (z (Fin.last a) i)).contDiffAt


private theorem smoothJet_sub {f g : Field d m} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ l, smoothJet (f - g) l = smoothJet f l - smoothJet g l := by
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [smoothJet, ih]
    funext x
    change fderiv ℝ (smoothJet f l - smoothJet g l) x (basis i) = _
    rw [fderiv_sub ((smoothJet_smooth hf l).differentiable (by simp) x)
      ((smoothJet_smooth hg l).differentiable (by simp) x)]
    rfl

/-- The supported weak jet yields a classical representative with uniform derivative bounds. -/
public theorem SupportedJetEmbed.proof : SupportedJetEmbed.Stmt := by
  intro d j R _hR
  let S := (volume (Metric.closedBall (0 : Point d) R)).toReal ^ (1 / 2 : ℝ) + 1
  refine ⟨((d : ℝ) + 1) ^ j * S, by dsimp [S]; positivity, ?_⟩
  intro m u J N hN hJ hbound
  have hJ' : HasWeakJet (j + d) univ (J []) J :=
    ⟨ae_eq_refl _, hJ.2⟩
  have hMem (l : List (Fin d)) (hl : l.length ≤ j + d) : MemLp (J l) 2 volume := by
    simpa only [Measure.restrict_univ] using hJ.2.1 l hl
  have hL1 (l : List (Fin d)) (hl : l.length ≤ j + d) := supported_l1 (hMem l hl) (hbound l hl).1
  let ρ (n : ℕ) := (kernel d n).normed (volume : Measure (Point d))
  let f (n : ℕ) : Field d m := mollify (ρ n) (J [])
  let F (n : ℕ) := smoothJet (f n)
  have h0 : ([] : List (Fin d)).length ≤ j + d := by simp
  have hρ (n : ℕ) : Integrable (ρ n) :=
    (kernel d n).continuous_normed.integrable_of_hasCompactSupport (kernel d n).hasCompactSupport_normed
  have hs (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (kernel d n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (kernel d n).contDiff_normed (hL1 [] h0).1.locallyIntegrable
  have hc (n : ℕ) : HasCompactSupport (f n) :=
    mollify_hasCompactSupport (kernel d n).hasCompactSupport_normed (hbound [] h0).1
  have hF (n : ℕ) (w : List (Fin d)) (hw : w.length ≤ j + d) :
      F n w = mollify (ρ n) (J w) :=
    smoothJet_mollify hJ' (kernel d n).contDiff_normed (kernel d n).hasCompactSupport_normed w hw
  obtain ⟨l, hl, hFTC⟩ := mixed_ftc (d := d) (m := m)
  have hlen (w : List (Fin d)) (hw : w.length ≤ j) : (l ++ w).length ≤ j + d := by
    simp only [List.length_append, hl]
    omega
  have hbd (n : ℕ) (w : List (Fin d)) (hw : w.length ≤ j) (x : Point d) :
      ‖F n w x‖ ≤ S * N := by
    have h := hlen w hw
    calc
      _ ≤ ∫ y, ‖F n (l ++ w) y‖ := hFTC (hs n) (hc n) w x
      _ ≤ ∫ y, ‖J (l ++ w) y‖ := by
        rw [hF n _ h]
        exact mollify_integral_bound (kernel d n).continuous_normed
          (kernel d n).hasCompactSupport_normed (kernel d n).nonneg_normed
          (kernel d n).integral_normed (hL1 _ h).1
      _ ≤ _ := (hL1 _ h).2.trans (by
        dsimp [S]
        exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (hbound _ h).2
          lpNorm_nonneg (by positivity))
  have hV (w : List (Fin d)) : ∃ V : Field d m,
      w.length ≤ j → TendstoUniformly (fun n => F n w) V atTop := by
    by_cases hw : w.length ≤ j
    · have hlen' := hlen w hw
      let g := J (l ++ w)
      let E (n : ℕ) := ∫ x, ‖mollify (ρ n) g x - g x‖
      have hE : Tendsto E atTop (𝓝 0) := mollify_tendsto_integral_norm (hL1 _ hlen').1
      obtain ⟨V, hV⟩ := uniform_limit (F := fun n => F n w) (fun ε hε => by
        obtain ⟨A, hA⟩ := eventually_atTop.mp (hE.eventually (gt_mem_nhds (half_pos hε)))
        refine ⟨A, fun a ha b hb x => ?_⟩
        have hi (n : ℕ) : Integrable (mollify (ρ n) g) :=
          (hρ n).integrable_convolution _ (hL1 _ hlen').1
        have hg : Integrable g := (hL1 _ hlen').1
        calc
          dist (F a w x) (F b w x) = ‖smoothJet (f a - f b) w x‖ := by
            rw [smoothJet_sub (hs a) (hs b), dist_eq_norm]
            rfl
          _ ≤ ∫ y, ‖smoothJet (f a - f b) (l ++ w) y‖ :=
            hFTC ((hs a).sub (hs b)) ((hc a).sub (hc b)) w x
          _ ≤ E a + E b := by
            rw [smoothJet_sub (hs a) (hs b)]
            change (∫ y, ‖(F a (l ++ w) - F b (l ++ w)) y‖) ≤ _
            rw [hF a _ hlen', hF b _ hlen']
            change (∫ y, ‖mollify (ρ a) g y - mollify (ρ b) g y‖) ≤
              (∫ y, ‖(mollify (ρ a) g - g) y‖) + ∫ y, ‖(mollify (ρ b) g - g) y‖
            rw [← integral_add ((hi a).sub hg).norm ((hi b).sub hg).norm]
            have hpoint (y : Point d) : ‖mollify (ρ a) g y - mollify (ρ b) g y‖ ≤
                ‖mollify (ρ a) g y - g y‖ + ‖mollify (ρ b) g y - g y‖ := by
              simpa only [dist_eq_norm] using
                (dist_triangle_right (mollify (ρ a) g y) (mollify (ρ b) g y) (g y))
            exact integral_mono ((hi a).sub (hi b)).norm (((hi a).sub hg).norm.add
              ((hi b).sub hg).norm) hpoint
          _ < ε := by linarith [hA a ha, hA b hb])
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose V hV using hV
  have hvc (w : List (Fin d)) (hw : w.length ≤ j) : Continuous (V w) :=
    (hV w hw).continuous (Frequently.of_forall fun n => (smoothJet_smooth (hs n) w).continuous)
  have hvd (w : List (Fin d)) (hw : w.length < j) :
      ∀ x, HasFDerivAt (V w) (assemble (fun i => V (i :: w) x)) x :=
    uniform_derivatives (hV w hw.le) (fun i => hV (i :: w) (by simpa using hw))
      (fun _ _ => rfl) (fun n => (smoothJet_smooth (hs n) w).differentiable (by simp))
  have hvb (w : List (Fin d)) (hw : w.length ≤ j) (x : Point d) : ‖V w x‖ ≤ S * N :=
    le_of_tendsto' ((hV w hw).tendsto_at x).norm (fun n => hbd n w hw x)
  have hvs := limit_smooth hvc hvd
  refine ⟨V [], hvs j [] (by simp), ?_, ?_⟩
  · have hAE : J [] =ᵐ[volume] u := by simpa only [Measure.restrict_univ] using hJ.1
    apply Filter.EventuallyEq.trans _ hAE
    filter_upwards [kernel_tendsto (hL1 [] h0).1.locallyIntegrable] with x hx
    exact tendsto_nhds_unique ((hV [] (by simp)).tendsto_at x) hx
  · intro a ha x _
    rw [one_pow, one_mul]
    exact (limit_bound (by dsimp [S]; positivity) hvs hvd hvb a [] (by simpa using ha) x).trans
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) ha)
          (by dsimp [S]; positivity))

end BoundaryLayers
