/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.GreenLimit
public import BoundaryLayers.Proofs.Regularity.ConeGreen.FiniteGreenMode
import BoundaryLayers.Proofs.Regularity.RationalLimit.PhaseRemoval
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay

/-! Stationary expressions for the exact mixed Fourier modes. -/

namespace BoundaryLayers.ConeGreen

open RationalLimit

variable {d m : ℕ}

public theorem exact_rotated_pair {n ω : Point d} {A : Coeff d m}
    {u v : LiftFunction d m} (hu : LiftClass n u) (j : PhaseMode d) {t : ℝ} (ht : 0 < t) :
    inner ℂ (exactPhasePart n u j t + -rotatedContract n n j (fun s => phaseE n u s j) t)
      (rotatedContract n ω j (fun s => phaseQ A n v s j) t) =
      inner ℂ (exactDepthMode n u j t) (phaseContract ω (phaseQ A n v t j)) := by
  have hφ : phaseRotation n j t • phaseU n u t j = phaseSlice (fun θ => u (θ, t)) j :=
    phase_removal (RationalLayer.slice_smooth hu.1 hu.2.1 ht.le) n j
  unfold exactPhasePart exactDepthMode rotatedContract
  rw [← hφ, smul_comm (Complex.I * (phaseA n j : ℂ)), ← smul_neg, ← smul_add,
    phaseContractCLM_apply ω, phaseRotation_inner, sub_eq_add_neg]

end BoundaryLayers.ConeGreen
