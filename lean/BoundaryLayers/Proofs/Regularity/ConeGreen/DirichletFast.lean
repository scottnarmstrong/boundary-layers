/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastApproach
public import BoundaryLayers.Proofs.Regularity.ConeGreen.TraceDerivative
import all BoundaryLayers.Proofs.Regularity.ConeGreen.TraceDerivative
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry

/-! The Green derivative of the fast part of the finite Dirichlet pairing. -/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {d m R : ℕ} {ell M : ℝ}
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "L'" => ContinuousLinearMap.adjoint L

/-- The fast Dirichlet slope is the sum of the Green pairings of each fast layer
with the corresponding full layer or free wave at the pole. -/
public theorem dirichlet_fast_green {ν ω : Point d}
    (hν : ‖ν‖ = 1) (hω : ‖ω‖ = 1) (hperp : inner ℝ ν ω = 0) (hell : 0 < ell)
    (hL : PhaseAccretive ell M L)
    {v h v' h' : Point d → U} {f f' : U}
    (hv : DifferentiableAt ℝ v ν) (hh : DifferentiableAt ℝ h ν)
    (hv' : ContinuousAt v' ν) (hh' : DifferentiableAt ℝ h' ν)
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    {C C' : Point d → ℝ} (hC : ContinuousAt C ν) (hC' : ContinuousAt C' ν)
    (hdec : ∀ᶠ n in 𝓝 ν, ∀ t ≥ 0,
      ‖evolve (ballOps L R J (unitNormal n)).generator (v n, h n) t‖ ≤ C n * Real.exp (-(t * b)))
    (hdec' : ∀ᶠ n in 𝓝 ν, ∀ t ≥ 0,
      ‖evolve (ballOps L' R J (unitNormal n)).generator (v' n, h' n) t‖ ≤ C' n * Real.exp (-(t * b')))
    {w zc : ℝ → U × U} (hw₀ : w 0 = (f', h' ν)) (hzc₀ : zc 0 = (f - v ν, 0))
    (hw : ∀ t, HasDerivAt w ((ballOps L' R J ν).generator (w t)) t)
    (hzc : ∀ t, HasDerivAt zc ((ballOps L R J ν).generator (zc t)) t)
    {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hwB : ∀ t ≥ 0, ‖w t‖ ≤ B') (hzcB : ∀ t ≥ 0, ‖zc t‖ ≤ B) :
    let o := ballOps L R J ν
    let p := ballOps L' R J ν
    let z := evolve o.generator (v ν, h ν)
    let w' := evolve p.generator (v' ν, h' ν)
    let G := -∫ t in Ioi (0 : ℝ), mixedIntegrand o p (normalArray ω) (z t) (w t)
    let G' := -∫ t in Ioi (0 : ℝ), mixedIntegrand p o (normalArray ω) (w' t) (zc t)
    HasDerivAt (fun r => inner ℂ f' (h (nearPoint ν ω r)) +
      inner ℂ (h' (nearPoint ν ω r)) (f - v (nearPoint ν ω r))) (G + star G') 0 := by
  intro o p z w' G G'
  let n := nearPoint ν ω
  have hG := fast_approach L hν hω hperp hell hL hv.continuousAt hh.continuousAt hb hC hdec hw hB' hwB
  have hzc' (t : ℝ) : HasDerivAt zc ((ballOps (ContinuousLinearMap.adjoint L') R J ν).generator (zc t)) t := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hzc t
  have hG' := fast_approach L' hν hω hperp hell (accretive_adjoint L hL) hv' hh'.continuousAt hb' hC'
    hdec' hzc' hB hzcB
  have deriv {u : Point d → U} (hu : DifferentiableAt ℝ u ν) :
      HasDerivAt (fun r => u (n r)) (fderiv ℝ u ν ω) 0 :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 (nearPoint_deriv ν ω) (nearPoint_zero ν ω).symm
  have hlim : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) *
      (inner ℂ f' (h (n r)) - inner ℂ (h' ν) (v (n r)))) (𝓝[>] 0) (𝓝 G) := by
    simpa only [hw₀, Prod.fst, Prod.snd] using hG
  have hlim' : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * inner ℂ (h' (n r)) (f - v ν))
      (𝓝[>] 0) (𝓝 (star G')) := by
    have hG'' : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * inner ℂ (f - v ν) (h' (n r)))
        (𝓝[>] 0) (𝓝 G') := by
      simpa only [n, hzc₀, Prod.fst, Prod.snd, inner_zero_left, sub_zero,
        ContinuousLinearMap.adjoint_adjoint] using hG'
    refine ((Complex.continuous_conj.tendsto G').comp hG'').congr fun r => ?_
    change star (((r⁻¹ : ℝ) : ℂ) * inner ℂ (f - v ν) (h' (n r))) = _
    have hi := inner_conj_symm (𝕜 := ℂ) (h' (n r)) (f - v ν)
    change star (inner ℂ (f - v ν) (h' (n r))) = _ at hi
    rw [star_mul', show star (((r⁻¹ : ℝ) : ℂ)) = _ from Complex.conj_ofReal _, hi]
  have hzero : inner ℂ f' (h (n 0)) - inner ℂ (h' ν) (v (n 0)) = 0 :=
    secant_center_zero ((continuousAt_const.inner (𝕜 := ℂ) (deriv hh).continuousAt).sub
      (continuousAt_const.inner (𝕜 := ℂ) (deriv hv).continuousAt)) hlim
  have hzero' : inner ℂ (h' (n 0)) (f - v ν) = 0 :=
    secant_center_zero ((deriv hh').continuousAt.inner (𝕜 := ℂ) continuousAt_const) hlim'
  apply dirichlet_fast_deriv (deriv hv) (deriv hh) (deriv hh')
  · simp only [n, nearPoint_zero] at hzero
    simpa only [n, nearPoint_zero, hzero, sub_zero] using hlim
  · simp only [n, nearPoint_zero] at hzero'
    simpa only [n, nearPoint_zero, hzero', sub_zero] using hlim'

end BoundaryLayers.ConeGreen
