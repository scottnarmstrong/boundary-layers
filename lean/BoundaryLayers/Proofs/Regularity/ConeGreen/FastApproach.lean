/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.BallSmooth
public import BoundaryLayers.Proofs.Regularity.BallSlope.Flows
import all BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry

/-! Mixed derivatives along the approach curve for fast boundary data. -/

open Filter Set MeasureTheory
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {d m R : ℕ}
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))

/-- A fast family with a continuous exponential bound can be paired against a fixed bounded
pole layer. -/
public theorem fast_approach {ν ω : Point d} {ell M : ℝ}
    (hν : ‖ν‖ = 1) (hω : ‖ω‖ = 1) (hperp : inner ℝ ν ω = 0)
    (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    {v h : Point d → U} (hv : ContinuousAt v ν) (hh : ContinuousAt h ν)
    {b : ℝ} (hb : 0 < b)
    {C : Point d → ℝ} (hC : ContinuousAt C ν)
    (hdec : ∀ᶠ n in 𝓝 ν, ∀ t ≥ 0,
      ‖evolve (ballOps L R J (unitNormal n)).generator (v n, h n) t‖ ≤ C n * Real.exp (-(t * b)))
    {w : ℝ → U × U}
    (hw : ∀ t, HasDerivAt w
      ((ballOps (ContinuousLinearMap.adjoint L) R J ν).generator (w t)) t)
    {C' : ℝ} (hC' : 0 ≤ C') (hwB : ∀ t ≥ 0, ‖w t‖ ≤ C') :
    Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) *
      (inner ℂ (w 0).1 (h (nearPoint ν ω r)) - inner ℂ (w 0).2 (v (nearPoint ν ω r))))
      (𝓝[>] 0) (𝓝 (-∫ t in Ioi (0 : ℝ), mixedIntegrand (ballOps L R J ν)
        (ballOps (ContinuousLinearMap.adjoint L) R J ν) (normalArray ω)
        (evolve (ballOps L R J ν).generator (v ν, h ν) t) (w t))) := by
  let n := nearPoint ν ω
  let o := fun x => ballOps L R J (unitNormal x)
  let z := fun r => evolve (ballOps L R J (n r)).generator (v (n r), h (n r))
  have hz (r t : ℝ) : HasDerivAt (z r) ((ballOps L R J (n r)).generator (z r t)) t :=
    evolve_deriv _ _ _
  have hn : Tendsto n (𝓝[>] 0) (𝓝 ν) := by
    have hn0 := (nearPoint_deriv ν ω).continuousAt.tendsto
    rw [nearPoint_zero] at hn0
    exact hn0.mono_left nhdsWithin_le_nhds
  have hunit : ∀ᶠ r : ℝ in 𝓝[>] 0, unitNormal (n r) = n r := by
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hs
    change 0 < r at hr
    exact unitNormal_unit (nearPoint_unit hν hω hperp (by rw [abs_of_pos hr]; exact hs.le))
  have hDecay : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ≥ 0, ‖z r t‖ ≤ max (C ν + 1) 0 * Real.exp (-(t * b)) := by
    filter_upwards [hn.eventually hdec, (hC.tendsto.comp hn).eventually_lt_const (lt_add_one (C ν)),
      hunit] with r hr hCr hnr
    intro t ht
    have hB := hr t ht
    rw [hnr] at hB
    exact hB.trans (mul_le_mul_of_nonneg_right (hCr.le.trans (le_max_left _ _)) (Real.exp_pos _).le)
  obtain ⟨_, hG, hQ⟩ := layer_smooth_at (R := R) hν L hell hL
  have hCont (t : ℝ) :
      ContinuousAt (fun x => evolve (o x).generator (v x, h x) t) ν :=
    continuousAt_evolve hG.continuousAt (hv.prodMk hh) t
  have hzPt (t : ℝ) (_ : 0 ≤ t) : Tendsto (fun r => z r t) (𝓝[>] 0) (𝓝 (z 0 t)) := by
    have hp := (hCont t).tendsto.comp hn
    have hz0 : evolve (o ν).generator (v ν, h ν) t = z 0 t := by
      simp only [z, n, o, nearPoint_zero, unitNormal_unit hν]
    rw [hz0] at hp
    refine hp.congr' ?_
    filter_upwards [hunit] with r hr
    change evolve (o (n r)).generator (v (n r), h (n r)) t = _
    rw [show (o (n r)).generator = (ballOps L R J (n r)).generator from by simp only [o, hr]]
  have hDepth := (ball_fixedDepth_continuousAt (R := R) hν L hell hL).tendsto.comp hn
  have hDepth' : Tendsto (fun r => fixedDepthMap (ballOps L R J (n r))) (𝓝[>] 0)
      (𝓝 (fixedDepthMap (ballOps L R J ν))) := by
    rw [unitNormal_unit hν] at hDepth
    refine hDepth.congr' ?_
    filter_upwards [hunit] with r hr
    change fixedDepthMap (ballOps L R J (unitNormal (n r))) = _
    rw [hr]
  have hFlux := hQ.continuousAt.tendsto.comp hn
  dsimp only [Function.comp_apply] at hFlux
  have hFlux' : Tendsto (fun r => (ballOps L R J (n r)).flux) (𝓝[>] 0) (𝓝 (ballOps L R J ν).flux) := by
    rw [unitNormal_unit hν] at hFlux
    refine hFlux.congr' ?_
    filter_upwards [hunit] with r hr
    change (ballOps L R J (unitNormal (n r))).flux = _
    rw [hr]
  have hlim := ball_fast_secant L hν hω hperp hell hL (nonzeroModes_subset _ _) hz hw hb (le_max_right _ _) hC'
    hDecay hwB hzPt hDepth' hFlux'
  simpa only [z, n, nearPoint_zero, evolve_zero] using hlim

end BoundaryLayers.ConeGreen
