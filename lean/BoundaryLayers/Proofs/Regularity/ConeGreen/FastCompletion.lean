/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastData
public import BoundaryLayers.Proofs.Regularity.ConeGreen.DirichletPole

/-! Completion of a selected fast Dirichlet layer at the pole. -/

open Set Filter
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ} {k : PhaseMode (D + 1)}
  {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}

local notation "ν" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "F" => activeModes R ν
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι" => (includeArray F J : V →L[ℂ] U)
local notation "π" => ContinuousLinearMap.adjoint ι

public theorem FastDirichletData.complete {x : PhaseSeq (D + 1) (PhaseVec (Fin m))}
    {δ b v h C} (data : FastDirichletData (R := R) k L x δ b v h C)
    (hk : k ≠ 0) (hL : PhaseAccretive ell M L) (hell : 0 < ell) :
    let o := ballOps L R J ν
    let o₀ := ballOps L R F ν
    let z₀ := evolve o.generator (v ν, h ν)
    let f := arrayRestrict J _ x
    ∃ zc : ℝ → U × U, zc 0 = (f - v ν, 0) ∧
      (∀ t, HasDerivAt zc (o.generator (zc t)) t) ∧
      (∀ t, ‖zc t‖ = ‖f - v ν‖) ∧
      (∀ t, o.flux (zc t) = 0) ∧
      (∀ t, HasDerivAt (fun s => z₀ s + zc s) (o.generator (z₀ t + zc t)) t) ∧
      ∀ t, o.gradient (z₀ t + zc t) = o₀.gradient (ballState L R ν x t) ∧
        o.flux (z₀ t + zc t) = o₀.flux (ballState L R ν x t) := by
  intro o o₀ z₀ f
  have hn := direction_unit hk
  have hdec := data.decay ν (Metric.mem_ball_self data.radius_pos)
  rw [unitNormal_unit hn] at hdec
  have hp : ∀ t, (π (z₀ t).1, π (z₀ t).2) =
      evolve o₀.generator (arrayRestrict F _ x, forwardGraph o₀.generator (arrayRestrict F _ x)) t
      ∧ (z₀ t).2 = ι (π (z₀ t).2) := fun t => data.pole_flow t
  obtain ⟨zc, hzc, hd, hnorm, _, hdFull, hm⟩ := dirichlet_pole_state ν L x hL hell hn
    (data.residual ν (Metric.mem_ball_self data.radius_pos)) (decay_limit data.rate_pos hdec) hp
  refine ⟨zc, hzc, hd, hnorm, ?_, hdFull, hm⟩
  intro t
  have h₁ := (hp t).1
  change (π (z₀ t).1, π (z₀ t).2) = ballState L R ν x t at h₁
  have h₂ := (hp t).2
  have hFast : o.flux (z₀ t) = o₀.flux (ballState L R ν x t) := by
    rw [← h₁]
    conv_lhs => rw [show z₀ t = ((z₀ t).1, (z₀ t).2) from rfl, h₂, flux_at_pole ν L]
  have hFull := (hm t).2
  rw [map_add, hFast, add_eq_left] at hFull
  exact hFull

end BoundaryLayers.ConeGreen
