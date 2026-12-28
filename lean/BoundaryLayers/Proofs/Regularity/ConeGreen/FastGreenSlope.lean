/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastCompletion
public import BoundaryLayers.Proofs.Regularity.ConeGreen.DirichletFast
public import BoundaryLayers.Proofs.Regularity.ConeGreen.GreenBound
public import BoundaryLayers.Proofs.Regularity.ConeGreen.SplitGreen
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry

/-! Evaluation of the fast slope on the completed pole states. -/

open Filter Set MeasureTheory
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ} {k : PhaseMode (D + 1)}
  {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}

local notation "ν" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "L'" => ContinuousLinearMap.adjoint L

public theorem fast_green_slope
    {x y : PhaseSeq (D + 1) (PhaseVec (Fin m))}
    {δ δ' b b' : ℝ} {v h v' h'} {C C'}
    (data : FastDirichletData (R := R) k L x δ b v h C)
    (data' : FastDirichletData (R := R) k L' y δ' b' v' h' C')
    (hk : k ≠ 0) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    {ω : Point (D + 1)} (hω : ‖ω‖ = 1) (ho : inner ℝ ν ω = 0)
    {zc wc : ℝ → U × U} :
    let o := ballOps L R J ν
    let p := ballOps L' R J ν
    let f := arrayRestrict J _ x
    let f' := arrayRestrict J _ y
    let z := evolve o.generator (v ν, h ν)
    let w := evolve p.generator (v' ν, h' ν)
    zc 0 = (f - v ν, 0) → wc 0 = (f' - v' ν, 0) →
    (∀ t, HasDerivAt zc (o.generator (zc t)) t) →
    (∀ t, HasDerivAt wc (p.generator (wc t)) t) →
    (∀ t, ‖zc t‖ = ‖f - v ν‖) → (∀ t, ‖wc t‖ = ‖f' - v' ν‖) →
    (∀ t, o.flux (zc t) = 0) → (∀ t, p.flux (wc t) = 0) →
    fderiv ℝ (fun n => inner ℂ f' (h n) + inner ℂ (h' n) (f - v n)) ν ω =
      -∫ t in Ioi (0 : ℝ), mixedIntegrand o p (normalArray ω) (z t + zc t) (w t + wc t) := by
  intro o p f f' z w hzc₀ hwc₀ hzc hwc hzcB hwcB hzcQ hwcQ
  have hν := direction_unit hk
  have hNear : ∀ᶠ n in 𝓝 ν, n ∈ Metric.ball ν δ := Metric.ball_mem_nhds _ data.radius_pos
  have hNear' : ∀ᶠ n in 𝓝 ν, n ∈ Metric.ball ν δ' := Metric.ball_mem_nhds _ data'.radius_pos
  have hz := data.decay ν (Metric.mem_ball_self data.radius_pos)
  have hw := data'.decay ν (Metric.mem_ball_self data'.radius_pos)
  rw [unitNormal_unit hν] at hz hw
  have hdw (t : ℝ) : HasDerivAt (fun s => w s + wc s) (p.generator (w t + wc t)) t := by
    rw [map_add]
    exact (evolve_deriv _ _ t).add (hwc t)
  have hw₀ : w 0 + wc 0 = (f', h' ν) := by
    rw [show w 0 = (v' ν, h' ν) from evolve_zero _ _, hwc₀]
    apply Prod.ext
    · change v' ν + (f' - v' ν) = f'
      abel
    · exact add_zero _
  have hwB (t : ℝ) (ht : 0 ≤ t) : ‖w t + wc t‖ ≤ max (C' ν) 0 + ‖f' - v' ν‖ := by
    have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht data'.rate_pos.le))
    have hM : ‖w t‖ ≤ max (C' ν) 0 :=
      (hw t ht).trans ((mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le (le_max_right _ _)).trans_eq
        (mul_one _))
    exact (norm_add_le _ _).trans (add_le_add hM (hwcB t).le)
  have hder := dirichlet_fast_green L hν hω ho hell hL data.potential_diff data.flux_diff
    data'.potential_diff.continuousAt data'.flux_diff data.rate_pos data'.rate_pos
    data.bound_cont data'.bound_cont (hNear.mono data.decay) (hNear'.mono data'.decay)
    hw₀ hzc₀ hdw hzc (norm_nonneg _) (by positivity) hwB (fun t _ => (hzcB t).le)
  let B := normalArray (R := R) (m := m) ω
  have h1 := mixed_integrable_of_bound o p B
    (continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hdw t).continuousAt)
    data.rate_pos (by positivity) hz hwB
  have h2' : IntegrableOn (fun t => mixedIntegrand p o B (w t) (zc t)) (Ioi 0) := mixed_integrable_of_bound p o B
    (continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hzc t).continuousAt)
    data'.rate_pos (norm_nonneg _) hw (fun t _ => (hzcB t).le)
  have h2 : IntegrableOn (fun t => mixedIntegrand o p B (zc t) (w t)) (Ioi 0) := by
    refine h2'.norm.mono' ?_ (ae_of_all _ fun t => ?_)
    · have he : (fun t => mixedIntegrand o p B (zc t) (w t)) =
          fun t => star (mixedIntegrand p o B (w t) (zc t)) :=
        funext fun t => (mixedIntegrand_swap o p B (zc t) (w t)).symm
      rw [he]
      exact continuous_star.comp_aestronglyMeasurable h2'.aestronglyMeasurable
    · rw [← mixedIntegrand_swap o p B (zc t) (w t), norm_star]
  let b₀ := fun n => inner ℂ f' (h n) + inner ℂ (h' n) (f - v n)
  have hd : DifferentiableAt ℝ b₀ ν :=
    (DifferentiableAt.inner ℂ (differentiableAt_const f') data.flux_diff).add
      (data'.flux_diff.inner ℂ ((differentiableAt_const f).sub data.potential_diff))
  have hd' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (nearPoint_deriv ν ω) (nearPoint_zero ν ω).symm
  exact (hd'.unique hder).trans (dirichlet_green_add_free o p B z zc w wc hzcQ hwcQ h1 h2)

end BoundaryLayers.ConeGreen
