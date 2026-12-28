/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.Flows
import BoundaryLayers.Proofs.Regularity.Ball.Layer
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Free waves at a rational pole and their interaction with the fast components. -/

open ContinuousLinearMap

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {d m R : ℕ} (ν : Point d)
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "F" => activeModes R ν
local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι" => (includeArray F J : V →L[ℂ] U)
local notation "π" => ContinuousLinearMap.adjoint ι

/-- An initial potential supported on the free modes evolves with constant norm and zero flux. -/
public theorem free_flow {ell M : ℝ} (hν : ‖ν‖ = 1) (hell : 0 < ell) (hL : PhaseAccretive ell M L)
    (u : U) (hu : π u = 0) :
    ∃ z : ℝ → U × U, z 0 = (u, 0) ∧
      (∀ t, HasDerivAt z ((ballOps L R J ν).generator (z t)) t) ∧
      ∀ t, ‖z t‖ = ‖u‖ ∧ (z t).2 = 0 ∧ (ballOps L R J ν).flux (z t) = 0 := by
  let o := ballOps L R J ν
  let p := ballOps L R F ν
  let a := evolve o.phase u
  have hproj (t : ℝ) : π (a t) = 0 := by
    have h := evolve_intertwine p.phase o.phase π (fun x => (phase_at_pole ν L x).symm) u t
    simpa only [a, hu, evolve, map_zero] using h.symm
  have hSlope (t : ℝ) : o.slope (a t, 0) = 0 := by
    rw [show (0 : U) = ι 0 from (map_zero ι).symm, slope_at_pole ν L, hproj]
    exact p.slope.map_zero
  have hTangent (t : ℝ) : o.tangent (a t) = 0 := by
    rw [tangent_at_pole ν L, hproj, map_zero]
  have hflux (t : ℝ) : o.flux (a t, 0) = 0 := by
    change o.coeff (o.tangent (a t) - o.normal (o.slope (a t, 0))) = 0
    rw [hSlope, hTangent, map_zero, sub_zero, map_zero]
  let K := 1 + max M 0 + ell⁻¹ + 4 * Real.pi * R
  have hR : 0 ≤ 4 * Real.pi * (R : ℝ) := by positivity
  have hEll : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell.le
  have hMax : 0 ≤ max M 0 := le_max_right _ _
  have hK : 0 < K := by dsimp [K]; linarith
  have hFreq : 4 * Real.pi * (R : ℝ) ≤ K := by dsimp [K]; linarith
  have hM : M ≤ K := by dsimp [K]; linarith [le_max_left M 0]
  have hiK : K⁻¹ ≤ ell := (inv_le_comm₀ hK hell).2 (by dsimp [K]; linarith)
  have hLayer : o.IsLayer K :=
    ball_layer L R J ν hν (nonzeroModes_subset _ _) hFreq hM hiK hL
  have hgen (t : ℝ) : o.generator (a t, 0) = (o.phase (a t), 0) := by
    change (o.phase (a t) + ContinuousLinearMap.adjoint o.embed (o.slope (a t, 0)),
      o.phase 0 - ContinuousLinearMap.adjoint o.tangent (o.flux (a t, 0))) = _
    rw [hSlope, hflux]
    simp only [map_zero, add_zero, sub_zero]
  have hnorm (t : ℝ) : ‖a t‖ = ‖u‖ := by
    have hd (s : ℝ) : HasDerivAt (fun r => inner ℂ (a r) (a r)) 0 s := by
      have h := evolve_deriv o.phase u s
      have h' := h.inner ℂ h
      change HasDerivAt (fun r => inner ℂ (a r) (a r))
        (inner ℂ (a s) (o.phase (a s)) + inner ℂ (o.phase (a s)) (a s)) s at h'
      rwa [hLayer.skew (a s) (a s), add_neg_cancel] at h'
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    have h' := congrArg (RCLike.re : ℂ → ℝ) h
    simpa only [inner_self_eq_norm_sq, show a 0 = u from evolve_zero _ _] using h'
  refine ⟨fun t => (a t, 0), congrArg (fun x => (x, (0 : U))) (evolve_zero _ _), ?_, ?_⟩
  · intro t
    rw [hgen]
    exact (evolve_deriv o.phase u t).prodMk (hasDerivAt_const t (0 : U))
  · intro t
    exact ⟨by simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), hnorm], rfl, hflux t⟩

end BoundaryLayers.ConeGreen
