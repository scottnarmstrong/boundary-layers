/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.PoleProjection
public import BoundaryLayers.Proofs.Regularity.ConeGreen.PoleTail

/-! Compatible fast traces, graph values and tail data. -/

open Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ} (k : PhaseMode (D + 1))
  (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))

local notation "ν" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "F" => activeModes R ν
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι" => (includeArray F J : V →L[ℂ] U)
local notation "π" => ContinuousLinearMap.adjoint ι

public structure FastDirichletData (x : PhaseSeq (D + 1) (PhaseVec (Fin m)))
    (δ b : ℝ) (v h : Point (D + 1) → U) (C : Point (D + 1) → ℝ) : Prop where
  radius_pos : 0 < δ
  rate_pos : 0 < b
  potential_diff : DifferentiableAt ℝ v ν
  flux_diff : DifferentiableAt ℝ h ν
  bound_cont : ContinuousAt C ν
  residual : ∀ n ∈ Metric.ball ν δ, π (arrayRestrict J _ x - v n) = 0
  decay : ∀ n ∈ Metric.ball ν δ, ∀ t ≥ 0,
    ‖evolve (ballOps L R J (unitNormal n)).generator (v n, h n) t‖ ≤ C n * Real.exp (-(t * b))
  graph : ∀ n ∈ Metric.ball ν δ, ‖n‖ = 1 → activeModes R n = J →
    h n = forwardGraph (ballOps L R J n).generator (v n)
  pole_flow : ∀ t, let z := evolve (ballOps L R J ν).generator (v ν, h ν) t
    (π z.1, π z.2) = ballState L R ν x t ∧ z.2 = ι (π z.2)
  pole_flux : ballFlux L R ν x = arrayExtend J _ (h ν)
  pole_flux_orthogonal : ∀ u : U, π u = 0 → inner ℂ (h ν) u = 0
  tail : ∀ j : slowModes R ν,
    (arrayRestrict J _ x - v ν) ⟨j, slowModes_subset R ν j.2⟩ = ballTail L R ν x j

public theorem exists_fast_dirichlet (x : PhaseSeq (D + 1) (PhaseVec (Fin m)))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0) :
    ∃ δ b v h C, FastDirichletData (R := R) k L x δ b v h C := by
  obtain ⟨δ, b, v, h, C, hδ, hb, hv, hh, hC, hres, hdec, X, _, hproj⟩ :=
    dirichlet_frame_decay (R := R) k L x hL hell hk
  have hν := direction_unit hk
  have hdec₀ := hdec ν (Metric.mem_ball_self hδ)
  rw [unitNormal_unit hν] at hdec₀
  have hp := pole_projection ν L x hL hell hν (decay_limit hb hdec₀) hproj
  have hz := hp 0
  simp only [evolve_zero] at hz
  refine ⟨δ, b, v, h, C, hδ, hb, hv, hh, hC, hres, hdec, ?_, hp, ?_, ?_,
    fast_pole_tail k L x (v ν) (h ν) hb hdec₀ hp⟩
  · intro n hn hn' hact
    have ht := hdec n hn
    rw [unitNormal_unit hn'] at ht
    exact fast_graph_of_decay L hL hell hn' (nonzeroModes_subset _ _)
      (fun j hj => (Finset.mem_filter.mp (show j ∈ activeModes R n from hact.symm ▸ hj)).2)
      (decay_limit hb ht)
  · have hb0 : ballFlux L R ν x = arrayExtend F _ (ballState L R ν x 0).2 := by
      simp [ballState, ballFlux]
    rw [hb0]
    rw [hz.2, show π (h ν) = (ballState L R ν x 0).2 from congrArg Prod.snd hz.1]
    exact (extend_restrict_extend (activeModes_subset _ _) _).symm
  · intro u hu
    rw [hz.2, ← adjoint_inner_right, hu, inner_zero_right]

end BoundaryLayers.ConeGreen
