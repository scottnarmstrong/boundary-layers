/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.Pairing
public import BoundaryLayers.Proofs.Regularity.BallSlope.Modes
public import BoundaryLayers.Proofs.Regularity.BallSlope.Graph

/-! Reciprocity of the ball graphs and their inverses. -/

namespace BoundaryLayers.BallSlope

open Ball

variable {d m R : ℕ} {ell M : ℝ} {n : Point d} {S : Finset (PhaseMode d)}
  {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}

local notation "U" => ModeArray S (PhaseVec (Fin m))
local notation "o" => ballOps L R S n
local notation "p" => ballOps (ContinuousLinearMap.adjoint L) R S n
local notation "X" => forwardGraph (LayerOps.generator o)
local notation "Y" => forwardGraph (LayerOps.generator p)

public theorem graph_pairing (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hn : ‖n‖ = 1)
    (hS : S ⊆ modeBall d R) (hfreq : ∀ k ∈ S, project n (phaseFreq k) ≠ 0) (u v : U) :
    inner ℂ v (X u) = inner ℂ (Y v) u := by
  have hpL := accretive_adjoint L hL
  obtain ⟨K, hK, hd⟩ := ball_dissipative hL hell hn hS hfreq
  obtain ⟨K', hK', hd'⟩ := ball_dissipative hpL hell hn hS hfreq
  obtain ⟨z, hz0, hzd, hzt⟩ := (forward_facts hK hd).2.2.2 u
  obtain ⟨w, hw0, hwd, hwt⟩ := (forward_facts hK' hd').2.2.2 v
  let C := max 2 (max (4 * Real.pi * R) (max M ell⁻¹))
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hmid : max (4 * Real.pi * R) (max M ell⁻¹) ≤ C := le_max_right _ _
  have hfC : 4 * Real.pi * R ≤ C := (le_max_left _ _).trans hmid
  have hMC : M ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hmid)
  have hEC : C⁻¹ ≤ ell := (inv_le_comm₀ hC hell).2
    ((le_max_right _ _).trans ((le_max_right _ _).trans hmid))
  have ho := ball_layer L R S n hn hS hfC hMC hEC hL
  have hp := ball_layer (ContinuousLinearMap.adjoint L) R S n hn hS hfC hMC hEC hpL
  have h := mixed_flow ho hp hC hC rfl rfl rfl rfl (ball_adjoint_coeff (R := R) (S := S) n L)
    hzd hwd hzt hwt
  rwa [hz0, hw0] at h

public theorem inverse_graph_pairing (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hn : ‖n‖ = 1)
    (hS : S ⊆ modeBall d R) (hfreq : ∀ k ∈ S, project n (phaseFreq k) ≠ 0) (u v : U) :
    inner ℂ v ((X).inverse u) = inner ℂ ((Y).inverse v) u := by
  obtain ⟨K, hK, hd⟩ := ball_dissipative hL hell hn hS hfreq
  obtain ⟨K', hK', hd'⟩ := ball_dissipative (accretive_adjoint L hL) hell hn hS hfreq
  have h := graph_pairing hL hell hn hS hfreq ((X).inverse u) ((Y).inverse v)
  rw [((forward_facts hK hd).2.2.1 u).2, ((forward_facts hK' hd').2.2.1 v).2] at h
  exact h.symm

end BoundaryLayers.BallSlope
