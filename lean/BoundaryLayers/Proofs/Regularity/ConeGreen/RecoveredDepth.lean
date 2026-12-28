/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.ModalState
public import BoundaryLayers.Proofs.Regularity.ConeGreen.PolePotential
public import BoundaryLayers.Proofs.Regularity.BallSlope.Modes
public import BoundaryLayers.Proofs.Regularity.Ball.Away

/-! Recovering the finite fixed-phase derivative from the rational Dirichlet gradient. -/

namespace BoundaryLayers.ConeGreen

open Ball BallSlope RationalLimit

variable {d m R : ℕ}
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (n : Point d)

local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))

public theorem recovered_dirichlet_depth (hn : ‖n‖ = 1)
    (x : PhaseSeq d (PhaseVec (Fin m))) {Z : ℝ → U × U}
    (hZ : ∀ t, HasDerivAt Z ((ballOps L R J n).generator (Z t)) t)
    (h₀ : (Z 0).1 = arrayRestrict J _ x)
    (hg : ∀ t, (ballOps L R J n).gradient (Z t) =
      (ballOps L R (activeModes R n) n).gradient (ballState L R n x t))
    (j : modeBall d R) (t : ℝ) :
    phaseRotation n j t • fixedDepth (ballOps L R J n) (Z t) j =
      (Complex.I * (phaseA n j : ℂ)) • dirichlet_pole_potential L R n x j t -
        phaseContractCLM n (phaseRotation n j t • ballDirichletGradient L R n x t j) := by
  have hg' (s : ℝ) : ballDirichletGradient L R n x s j =
      (ballOps L R J n).gradient (Z s) j := by
    unfold ballDirichletGradient
    rw [BallLimit.extend_of_mem _ _ j.2, hg]
  rw [ball_fixedDepth_coordinate L n hn, smul_sub, ← map_smul, ← hg' t,
    smul_comm _ (Complex.I * (phaseA n j : ℂ))]
  by_cases hj : j.val ∈ J
  · rw [extend_apply, dite_eq_left hj]
    have hp := finite_potential_eq (nonzeroModes_subset _ _) L n hZ ⟨j, hj⟩ t
    rw [h₀, Ball.restrict_apply] at hp
    have hS (s : ℝ) : (ballOps L R J n).slope (Z s) j =
        -phaseContractCLM n (ballDirichletGradient L R n x s j) := by
      rw [hg', ball_slope_coordinate L n hn]
    simp_rw [hS, smul_neg, ← map_smul] at hp
    rw [hp]
    rfl
  · have hzero : j.val = 0 := by
      by_contra hz
      exact hj (mem_nonzeroModes.mpr ⟨hz, (Finset.mem_filter.mp j.2).2⟩)
    have ha : phaseA n j = 0 := by simp [phaseA, hzero, phaseFreq, show lattice (0 : PhaseMode d) = 0 by ext i; simp [lattice, vec]]
    simp only [ha, Complex.ofReal_zero, mul_zero, zero_smul]

end BoundaryLayers.ConeGreen
