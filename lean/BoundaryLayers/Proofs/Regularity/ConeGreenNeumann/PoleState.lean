/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.Family
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.PolePotential
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
public import BoundaryLayers.Proofs.Regularity.ConeGreen.ModalState
import BoundaryLayers.Proofs.Regularity.BallSlope.Decay

/-! Matching the fast Neumann pole state with the recovered finite potential and gradient. -/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball BallSlope BallLimit ConeGreen NeumannTrace RationalLimit

variable {D m R : ℕ} {ell M : ℝ} {k : PhaseMode (D + 1)}
variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {F : FastFamily (D + 1) m R}

local notation "ν" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "B" => modeBall (D + 1) R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "o" => ballOps L R J ν

public theorem FastFamily.Valid.pole_gradient (hF : @FastFamily.Valid D m R F k L x)
    (hk : k ≠ 0) (hell : 0 < ell) (hL : PhaseAccretive ell M L) (t : ℝ) :
    arrayExtend B _ ((o).gradient (F.state L ν t)) = finiteGradient L R ν x t := by
  let C := coeffB L B
  have hC : C.IsInvertible := coercive_invertible (inv_pos.mpr hell) (by
    simpa only [inv_inv] using coeffB_accretive hL.2 B)
  have heq := hF.pole_flux t
  rw [unitNormal_unit (direction_unit hk)] at heq
  change C ((o).gradient (F.state L ν t)) =
    C ((ballOps L R (activeModes R ν) ν).gradient (ballFluxState L R ν x t)) at heq
  have h := congrArg C.inverse heq
  simp only [hC.inverse_apply_self] at h
  exact congrArg (arrayExtend B _) h

public theorem FastFamily.Valid.pole_potential (hF : @FastFamily.Valid D m R F k L x)
    (hk : k ≠ 0) (hell : 0 < ell) (hL : PhaseAccretive ell M L) (j : J) (t : ℝ) :
    phaseRotation ν j t • (F.state L ν t).1 j = finitePolePotential L R ν x j t := by
  let Z := F.state L ν
  let jB : B := ⟨j, nonzeroModes_subset _ _ j.2⟩
  let u := fun s => phaseRotation ν j s • (Z s).1 j
  let W := fun s => phaseRotation ν j s • (o).slope (Z s) jB
  let q := fun s => phaseContractCLM ν (phaseRotation ν j s • finiteGradient L R ν x s j)
  have hn := direction_unit hk
  have hZe : Z = evolve (o).generator (F.value ν, F.flux ν) := by
    funext s
    simp only [Z, FastFamily.state, unitNormal_unit hn]
  have hZ (s : ℝ) : HasDerivAt Z ((o).generator (Z s)) s := by
    rw [hZe]
    exact evolve_deriv (o).generator (F.value ν, F.flux ν) s
  have hprimitive (s : ℝ) : u s = (Z 0).1 j + ∫ a in 0..s, W a :=
    finite_potential_eq (nonzeroModes_subset _ _) L ν hZ j s
  have hWq (s : ℝ) : W s = -q s := by
    change phaseRotation ν j s • (o).slope (Z s) jB =
      -phaseContractCLM ν (phaseRotation ν j s • finiteGradient L R ν x s j)
    rw [show finiteGradient L R ν x s j = (o).gradient (Z s) jB from by
      rw [← hF.pole_gradient hk hell hL s]
      rw [Ball.extend_apply, dite_eq_left jB.2]]
    rw [map_smul, ball_slope_coordinate L ν hn, smul_neg]
  have hd := hF.decay ν (Metric.mem_ball_self hF.radius_pos)
  have hb (s : ℝ) (hs : 0 ≤ s) : ‖W s‖ ≤ ‖(o).slope‖ * F.bound ν * Real.exp (-(s * F.rate⁻¹)) := by
    simp only [W, norm_smul, norm_phaseRotation, one_mul]
    exact ((PiLp.norm_apply_le _ _).trans (((o).slope.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hd s hs) (norm_nonneg _)))).trans_eq (by ring)
  have hc : Continuous W := (continuous_phaseRotation ν j).smul
    ((PiLp.continuous_apply 2 _ jB).comp
      ((o).slope.continuous.comp (continuous_iff_continuousAt.mpr fun s => (hZ s).continuousAt)))
  have hi := decay_integrable (inv_pos.mpr hF.rate_pos) hc hb
  have hu0 : Tendsto u atTop (𝓝 0) := by
    apply decay_limit (inv_pos.mpr hF.rate_pos)
    intro s hs
    simp only [u, norm_smul, norm_phaseRotation, one_mul]
    exact ((PiLp.norm_apply_le _ _).trans (norm_fst_le _)).trans (hd s hs)
  have hlim := ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_add ((Z 0).1 j)).congr
    (fun s => (hprimitive s).symm)
  have hcenter := tendsto_nhds_unique hlim hu0
  simp_rw [hWq, integral_neg] at hcenter
  have hcenter' : (Z 0).1 j = ∫ a in Ioi (0 : ℝ), q a :=
    sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hcenter)
  change u t = (∫ a in Ioi (0 : ℝ), q a) - ∫ a in 0..t, q a
  rw [hprimitive t, hcenter']
  simp only [hWq, intervalIntegral.integral_neg, sub_eq_add_neg]

end BoundaryLayers.ConeGreenNeumann
