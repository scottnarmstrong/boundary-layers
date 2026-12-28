/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.NeumannFast
import all BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData

/-! The finite Neumann traces and the properties used by the two parts of the pairing. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ}

local notation "J" => nonzeroModes (D + 1) R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "G" => PhaseSeq (D + 1) (PhaseGrad (D + 1) m)

public structure FastFamily (d m R : ℕ) where
  radius : ℝ
  rate : ℝ
  value : Point d → ModeArray (nonzeroModes d R) (PhaseVec (Fin m))
  flux : Point d → ModeArray (nonzeroModes d R) (PhaseVec (Fin m))
  bound : Point d → ℝ

variable {k : PhaseMode (D + 1)}
variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}

local notation "ν" => direction k
local notation "f" => (fun n => neumannDatum (R := R) J (unitNormal n) L x)

@[expose] public noncomputable def FastFamily.state (F : FastFamily (D + 1) m R) (L : G →L[ℂ] G) (n : Point (D + 1))
    (t : ℝ) : U × U :=
  evolve (ballOps L R J (unitNormal n)).generator (F.value n, F.flux n) t

public structure FastFamily.Valid (F : FastFamily (D + 1) m R) (k : PhaseMode (D + 1))
    (L : G →L[ℂ] G) (x : G) : Prop where
  radius_pos : 0 < F.radius
  rate_pos : 0 < F.rate
  datum_diff : DifferentiableAt ℝ (fun n => neumannDatum (R := R) J (unitNormal n) L x) (direction k)
  value_diff : DifferentiableAt ℝ F.value (direction k)
  flux_diff : DifferentiableAt ℝ F.flux (direction k)
  residual_supported : ∀ n ∈ Metric.ball (direction k) F.radius,
    (ContinuousLinearMap.adjoint (incl (m := m) (R := R) (direction k))) (neumannDatum (R := R) J (unitNormal n) L x - F.flux n) = 0
  datum_pole : neumannDatum (R := R) J (unitNormal (direction k)) L x = F.flux (direction k)
  graph : ∀ n ∈ Metric.ball (direction k) F.radius, ‖n‖ = 1 → activeModes R n = J →
    F.value n = (forwardGraph (ballOps L R J n).generator).inverse (F.flux n)
  pairing : ∀ y : G, inner ℂ y (ballGradient L R (direction k) x) =
    inner ℂ (neumannDatum (R := R) J (unitNormal (direction k)) L y) (F.value (direction k))
  bound_continuous : ContinuousAt F.bound (direction k)
  decay : ∀ n ∈ Metric.ball (direction k) F.radius, ∀ t ≥ 0,
    ‖F.state L n t‖ ≤ F.bound n * Real.exp (-(t * F.rate⁻¹))
  pole_flux : ∀ t, (ballOps L R J (unitNormal (direction k))).flux (F.state L (direction k) t) =
    (ballOps L R (activeModes R (direction k)) (direction k)).flux (ballFluxState L R (direction k) x t)

public theorem exists_fastFamily (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0) :
    ∃ F : FastFamily (D + 1) m R, @FastFamily.Valid D m R F k L x := by
  obtain ⟨δ, B, v, h, C, hδ, hB, hf, hv, hh, hres, hbase, hgraph, hp, hC, hdec, hFlux⟩ :=
    neumann_local (D := D) (m := m) (R := R) L k x hL hell hk
  let F : FastFamily (D + 1) m R := ⟨δ, B, v, h, C⟩
  refine ⟨F, ?_⟩
  exact @FastFamily.Valid.mk D m R F k L x hδ hB hf hv hh hres hbase hgraph hp hC hdec hFlux

public theorem FastFamily.Valid.residual_limit {F : FastFamily (D + 1) m R} (hF : @FastFamily.Valid D m R F k L x)
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0)
    (ω : Point (D + 1)) (hω : ‖ω‖ = 1) (hperp : inner ℝ ν ω = 0)
    (c : ℤ) (hc : c ∈ slowIndices R k) :
    let j : J := ⟨c • k, slowModes_subset R ν (slow_indices_mem hk hc)⟩
    Tendsto (fun r : ℝ => r⁻¹ • ((f (nearPoint ν ω r) - F.flux (nearPoint ν ω r) : U) j))
      (𝓝[>] 0) (𝓝 (‖phaseFreq (c • k)‖ •
        (Complex.I • phaseContract (slowFreq c ω) (ballCurrent L R ν x (c • k))))) := by
  obtain ⟨_, hA, hQ⟩ := layer_smooth_at (R := R) (direction_unit hk) L hell hL
  exact neumann_residual_limit (D := D) (m := m) (R := R) L k x hk hF.radius_pos hF.rate_pos F.value F.flux F.bound
    hF.bound_continuous hQ.continuousAt
    (continuousAt_evolve hA.continuousAt (hF.value_diff.continuousAt.prodMk hF.flux_diff.continuousAt))
    hF.decay hF.pole_flux ω hω hperp c hc

end BoundaryLayers.ConeGreenNeumann
