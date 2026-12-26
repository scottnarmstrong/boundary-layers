/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-! The uniqueness up to constants used in SLN L617–623. The reflected bump test follows the
mollifier calculation in `BoundaryLayers/Proofs/Cell/VolumeMean/WOneApproximation.lean`. -/

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ContDiff Convolution Topology

namespace BoundaryLayers

variable {d m : ℕ}

private def weakMollify (b : ContDiffBump (0 : Point d)) (f : Field d m) : Field d m :=
  f ⋆[(lsmul ℝ ℝ (E := Value m)).flip, volume] b.normed volume

private theorem weakMollify_fderiv_zero {S : Set (Point d)} (hS : IsOpen S)
    {v : Field d m} (hv : HasWeakGradientOn S v 0)
    (hi : Integrable (S.indicator v)) (b : ContDiffBump (0 : Point d))
    {x : Point d} (hx : closedBall x b.rOut ⊆ S) :
    fderiv ℝ (weakMollify b (S.indicator v)) x = 0 := by
  let k : Point d → ℝ := b.normed volume
  let f : Field d m := S.indicator v
  let L := (lsmul ℝ ℝ (E := Value m)).flip
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hkc : HasCompactSupport k := b.hasCompactSupport_normed
  have hder := (hkc.hasFDerivAt_convolution_right L hi.locallyIntegrable
    (hk.of_le (by simp)) x).fderiv
  suffices hh : ∀ i, fderiv ℝ (weakMollify b (S.indicator v)) x (basis i) = 0 by
    ext1 z
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z, map_sum]
    simp only [EuclideanSpace.basisFun_apply,
      show ∀ i : Fin d, EuclideanSpace.single i (1 : ℝ) = basis i from fun _ => rfl,
      map_smul, hh, smul_zero, Finset.sum_const_zero, zero_apply]
  intro i
  change fderiv ℝ (f ⋆[L, volume] k) x (basis i) = 0
  rw [hder]
  have hki : Integrable (fun y => L.precompR (Point d) (f y) (fderiv ℝ k (x - y))) :=
    (hkc.fderiv ℝ).convolutionExists_right _ hi.locallyIntegrable
      (hk.continuous_fderiv (by simp)) x
  rw [convolution_def, ContinuousLinearMap.integral_apply hki]
  change (∫ y, (derivCoord i k (x - y)) • f y) = 0
  have hi₀ : Integrable (fun y => derivCoord i k (x - y) • f y) :=
    (ContinuousLinearMap.apply ℝ (Value m) (basis i)).integrable_comp hki
  set z : Value m := ∫ y, derivCoord i k (x - y) • f y with hz
  suffices hh : ∀ a : Value m, inner ℝ a z = 0 by
    exact inner_self_eq_zero.mp (hh z)
  intro a
  let ψ : Field d m := fun y => k (x - y) • a
  have hψ : ContDiff ℝ ∞ ψ := (hk.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hψs : tsupport ψ ⊆ closedBall x b.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy' : x - y ∈ Function.support k := fun h => hy (by simp [ψ, h])
    rw [show k = b.normed volume from rfl, b.support_normed_eq, mem_ball_zero_iff] at hy'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hy'.le
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hψs
  have hψd (y : Point d) : derivCoord i ψ y = -(derivCoord i k (x - y)) • a := by
    have hsub := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y)
    have hcomp := ((hk.differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub)
    change fderiv ℝ (fun y => (k ∘ (x - ·)) y • a) y (basis i) = _
    rw [show fderiv ℝ (fun y => (k ∘ (x - ·)) y • a) y = _ from
      (hcomp.smul_const a).fderiv]
    simp [derivCoord, ContinuousLinearMap.smulRight_apply]
  have hweak := (hv.2.2 i ψ ⟨hψ, hψc, fun _ => hψs.trans hx⟩).2.2
  have hrow : fluxRow (0 : FluxField d m) i = 0 := rfl
  rw [hrow] at hweak
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, neg_zero] at hweak
  have hzint : (fun y => inner ℝ a (derivCoord i k (x - y) • f y)) =
      S.indicator (fun y => -inner ℝ (v y) (derivCoord i ψ y)) := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, hψd, inner_smul_right, inner_smul_right,
        real_inner_comm (f y) a, show f y = v y from indicator_of_mem hy v]
      ring
    · simp [f, hy]
  rw [hz, ← innerSL_apply_apply, ← (innerSL ℝ a).integral_comp_comm hi₀]
  change (∫ y, inner ℝ a (derivCoord i k (x - y) • f y)) = 0
  rw [hzint, integral_indicator hS.measurableSet, integral_neg, hweak, neg_zero]

private def weakBump (d : ℕ) (j : ℕ) : ContDiffBump (0 : Point d) where
  rIn := ((j : ℝ) + 1)⁻¹
  rOut := 2 * ((j : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < ((j : ℝ) + 1)⁻¹ := by positivity
    linarith

private theorem weakBump_tendsto (d : ℕ) :
    Tendsto (fun j => (weakBump d j).rOut) atTop (𝓝 0) := by
  have htop : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (x := (2 : ℝ)) |>.mul (tendsto_inv_atTop_zero.comp htop)
  simpa [weakBump, Function.comp_def] using h

private theorem eventually_mollify_eq {S : Set (Point d)} (hS : IsOpen S) (hc : Convex ℝ S)
    {v : Field d m} (hv : HasWeakGradientOn S v 0) (hi : Integrable (S.indicator v))
    {x y : Point d} (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᶠ j in atTop,
      weakMollify (weakBump d j) (S.indicator v) x =
        weakMollify (weakBump d j) (S.indicator v) y := by
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.mp hS x hx
  obtain ⟨s, hs, hys⟩ := Metric.isOpen_iff.mp hS y hy
  filter_upwards [(weakBump_tendsto d).eventually (gt_mem_nhds hr),
    (weakBump_tendsto d).eventually (gt_mem_nhds hs)] with j hjr hjs
  let b := weakBump d j
  let E : Set (Point d) := {z | ∀ w ∈ closedBall (0 : Point d) b.rOut, z + w ∈ S}
  have hE : Convex ℝ E := by
    intro a ha c hc' t u ht hu htu w hw
    have he : (t • a + u • c) + w = t • (a + w) + u • (c + w) := by
      simp only [smul_add]
      rw [add_add_add_comm, ← add_smul, htu, one_smul]
    rw [he]
    exact hc (ha w hw) (hc' w hw) ht hu htu
  have hxE : x ∈ E := by
    intro w hw
    apply hxr
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hw).trans_lt hjr
  have hyE : y ∈ E := by
    intro w hw
    apply hys
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hw).trans_lt hjs
  have hder (z : Point d) (hz : z ∈ E) : fderiv ℝ (weakMollify b (S.indicator v)) z = 0 := by
    apply weakMollify_fderiv_zero hS hv hi b
    intro w hw
    simpa using hz (w - z) (mem_closedBall_zero_iff.mpr (by simpa [dist_eq_norm] using hw))
  have hk : ContDiff ℝ 1 (b.normed (volume : Measure (Point d))) :=
    b.contDiff_normed (n := 1)
  have hdif : Differentiable ℝ (weakMollify b (S.indicator v)) := fun z =>
    (b.hasCompactSupport_normed.hasFDerivAt_convolution_right
      (lsmul ℝ ℝ (E := Value m)).flip hi.locallyIntegrable hk z).differentiableAt
  have hle := hE.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdif z) (C := 0) (fun z hz => by simp [hder z hz]) hyE hxE
  simpa [sub_eq_zero] using hle

/-- A weakly constant field on a bounded open convex set has a constant representative. -/
public theorem weakGradientZero_ae_const {S : Set (Point d)} (hS : IsOpen S)
    (hc : Convex ℝ S) (hne : S.Nonempty) (hb : Bornology.IsBounded S)
    {v : Field d m} (hv : HasWeakGradientOn S v 0) :
    ∃ c : Value m, v =ᵐ[volume.restrict S] fun _ => c := by
  have : IsFiniteMeasure ((volume : Measure (Point d)).restrict S) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : Integrable (S.indicator v) := (integrable_indicator_iff hS.measurableSet).mpr
    (hv.1.integrable (by norm_num))
  have hae : ∀ᵐ x ∂volume, Tendsto (fun j => weakMollify (weakBump d j) (S.indicator v) x)
      atTop (𝓝 (S.indicator v x)) := by
    have ht := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (weakBump_tendsto d) (K := 2) (Eventually.of_forall (fun j => le_rfl)) hi.locallyIntegrable
    filter_upwards [ht] with x hx
    simpa only [weakMollify, convolution_eq_swap (L := lsmul ℝ ℝ), convolution_def,
      ContinuousLinearMap.flip_apply] using hx
  have hae' := ae_restrict_of_ae (s := S) hae
  have hpos := hS.measure_pos (volume : Measure (Point d)) hne
  have : NeZero ((volume : Measure (Point d)).restrict S) :=
    ⟨fun h => hpos.ne' (by simpa using congrArg (fun μ : Measure (Point d) => μ univ) h)⟩
  obtain ⟨y, hy, hyL⟩ := ((ae_restrict_mem hS.measurableSet).and hae').exists
  refine ⟨v y, ?_⟩
  filter_upwards [ae_restrict_mem hS.measurableSet, hae'] with x hx hxL
  have he := eventually_mollify_eq hS hc hv hi hx hy
  have heq := tendsto_nhds_unique (hxL.congr' he) hyL
  simpa [hx, hy] using heq

end BoundaryLayers
