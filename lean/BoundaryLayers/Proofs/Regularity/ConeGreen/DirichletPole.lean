/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.PoleFlow
public import BoundaryLayers.Defs.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import BoundaryLayers.Proofs.Regularity.Ball.Layer

/-! Reconstruction of the whole rational Dirichlet state from the fast trace and a free wave. -/

open ContinuousLinearMap Filter
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {d m R : ℕ} {ell M : ℝ} (n : Point d)
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "F" => activeModes R n
local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι" => (includeArray F J : V →L[ℂ] U)
local notation "π" => ContinuousLinearMap.adjoint ι

/-- The full Dirichlet potential is obtained by adding the missing free boundary modes.
The gradient and the flux agree with those computed from the active Galerkin state. -/
public theorem dirichlet_pole_state (x : PhaseSeq d (PhaseVec (Fin m)))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hn : ‖n‖ = 1) {v h : U}
    (hres : π (arrayRestrict J _ x - v) = 0)
    (hdec : Tendsto (evolve (ballOps L R J n).generator (v, h)) atTop (𝓝 0))
    {X : V →L[ℂ] V}
    (hproj : ∀ t, let z := evolve (ballOps L R J n).generator (v, h) t
      (π z.1, π z.2) = evolve (ballOps L R F n).generator
        (arrayRestrict F _ x, X (arrayRestrict F _ x)) t ∧ z.2 = ι (π z.2)) :
    let o := ballOps L R J n
    let o₀ := ballOps L R F n
    let z₀ := evolve o.generator (v, h)
    ∃ zc : ℝ → U × U, zc 0 = (arrayRestrict J _ x - v, 0) ∧
      (∀ t, HasDerivAt zc (o.generator (zc t)) t) ∧
      (∀ t, ‖zc t‖ = ‖arrayRestrict J _ x - v‖) ∧
      (z₀ 0 + zc 0).1 = arrayRestrict J _ x ∧
      (∀ t, HasDerivAt (fun s => z₀ s + zc s) (o.generator (z₀ t + zc t)) t) ∧
      ∀ t, o.gradient (z₀ t + zc t) = o₀.gradient (ballState L R n x t) ∧
        o.flux (z₀ t + zc t) = o₀.flux (ballState L R n x t) := by
  intro o o₀ z₀
  let f := arrayRestrict F (PhaseVec (Fin m)) x
  let Z := evolve o₀.generator (f, X f)
  have hlim : Tendsto Z atTop (𝓝 0) := by
    have hP : Continuous (fun z : U × U => (π z.1, π z.2)) :=
      ((π).continuous.comp continuous_fst).prodMk ((π).continuous.comp continuous_snd)
    have h := (hP.tendsto (0 : U × U)).comp hdec
    have h' := h.congr (fun t => (hproj t).1)
    simpa only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero] using h'
  obtain ⟨K, hK, hd⟩ := ball_dissipative hL hell hn
    ((activeModes_subset R n).trans (nonzeroModes_subset _ _)) (fun j hj => (Finset.mem_filter.mp hj).2)
  have hgraph : X f = forwardGraph o₀.generator f := by
    have hg := forward_unique hK hd (z := Z) (evolve_deriv _ _) hlim
    have hz0 : Z 0 = (f, X f) := evolve_zero _ _
    rwa [hz0] at hg
  have hBall (t : ℝ) : Z t = ballState L R n x t := by
    change evolve o₀.generator (f, X f) t = _
    rw [hgraph]
    rfl
  obtain ⟨zc, hzc₀, hzc, hzcNorm⟩ := free_flow n L hn hell hL _ hres
  refine ⟨zc, hzc₀, hzc, fun t => (hzcNorm t).1, ?_, ?_, ?_⟩
  · rw [show z₀ 0 = (v, h) from evolve_zero _ _, hzc₀, Prod.fst_add]
    change v + (arrayRestrict J _ x - v) = _
    abel
  · intro t
    rw [map_add]
    exact (evolve_deriv _ _ t).add (hzc t)
  · intro t
    have hzcFlux : o.flux (zc t) = 0 := (hzcNorm t).2.2
    have hzcGrad : o.gradient (zc t) = 0 := by
      let K := 1 + max M 0 + ell⁻¹ + 4 * Real.pi * R
      have hR : 0 ≤ 4 * Real.pi * (R : ℝ) := by positivity
      have hEll : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell.le
      have hMax : 0 ≤ max M 0 := le_max_right _ _
      have hK : 0 < K := by dsimp [K]; linarith
      have hFreq : 4 * Real.pi * (R : ℝ) ≤ K := by dsimp [K]; linarith
      have hM : M ≤ K := by dsimp [K]; linarith [le_max_left M 0]
      have hiK : K⁻¹ ≤ ell := (inv_le_comm₀ hK hell).2 (by dsimp [K]; linarith)
      have ho := ball_layer L R J n hn (nonzeroModes_subset _ _) hFreq hM hiK hL
      have h := ho.accretive (o.gradient (zc t))
      change K⁻¹ * ‖o.gradient (zc t)‖ ^ 2 ≤ (inner ℂ (o.gradient (zc t)) (o.flux (zc t))).re at h
      rw [hzcFlux, inner_zero_right, Complex.zero_re] at h
      by_contra hne
      exact (not_lt_of_ge h) (mul_pos (inv_pos.mpr hK) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    have hZ1 := (hproj t).1
    change (π (z₀ t).1, π (z₀ t).2) = Z t at hZ1
    have hZ2 := (hproj t).2
    change (z₀ t).2 = ι (π (z₀ t).2) at hZ2
    have heq : o.gradient (z₀ t) = o₀.gradient (Z t) := by
      rw [← hZ1]
      change o.tangent (z₀ t).1 - o.normal (o.slope (z₀ t)) =
        o₀.tangent (π (z₀ t).1) - o₀.normal (o₀.slope (π (z₀ t).1, π (z₀ t).2))
      rw [tangent_at_pole n L]
      congr 1
      conv_lhs => rw [show z₀ t = ((z₀ t).1, (z₀ t).2) from rfl, hZ2, slope_at_pole n L]
      rfl
    have hQ : o.flux (z₀ t) = o₀.flux (Z t) := by
      change o.coeff (o.gradient (z₀ t)) = o.coeff (o₀.gradient (Z t))
      rw [heq]
    exact ⟨by rw [map_add, hzcGrad, add_zero, heq, hBall],
      by rw [map_add, hzcFlux, add_zero, hQ, hBall]⟩

end BoundaryLayers.ConeGreen
