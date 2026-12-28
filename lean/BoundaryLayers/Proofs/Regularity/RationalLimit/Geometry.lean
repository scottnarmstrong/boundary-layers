/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation
import all BoundaryLayers.Proofs.Regularity.BallLimit.Cauchy

/-! Lattice and cutoff facts. -/

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

public theorem direction_norm {k : PhaseMode d} (hk : k ≠ 0) : ‖direction k‖ = 1 := by
  have hp : 0 < ‖lattice k‖ := norm_pos_iff.mpr (Interpolation.lattice_ne_zero hk)
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']

public theorem project_phaseFreq (n : Point d) (j : PhaseMode d) :
    project n (phaseFreq j) = (2 * Real.pi) • project n (lattice j) := by
  rw [phaseFreq, project, project, real_inner_smul_right, smul_sub, smul_smul]

public theorem phase_gap {k j : PhaseMode d} (hk : k ≠ 0)
    (hj : project (direction k) (phaseFreq j) ≠ 0) :
    2 * Real.pi / ‖lattice k‖ ≤ phaseP (direction k) j := by
  have hj' : j ≠ 0 := by
    intro h
    apply hj
    rw [project_phaseFreq, h]
    have h0 : lattice (0 : PhaseMode d) = 0 := by
      apply PiLp.ext
      intro i
      simp [lattice, vec]
    simp [h0, project]
  have hs := (RegLatticeSeparation.proof d k j hk hj').2.1
  change project (direction k) (lattice j) = 0 ∨
    ‖lattice k‖⁻¹ ≤ ‖project (direction k) (lattice j)‖ at hs
  rcases hs with h | h
  · exact (hj (by rw [project_phaseFreq, h, smul_zero])).elim
  · rw [phaseP, project_phaseFreq, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h (by positivity)

public theorem tail_outside (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) {j : PhaseMode d}
    (hj : j ∉ modeBall d R) : ballTail L R n x j = x j := by
  unfold ballTail
  simp only [BallLimit.extend_of_notMem _ _ hj, smul_zero, MeasureTheory.integral_zero, add_zero]

public theorem current_outside (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) {j : PhaseMode d}
    (hj : j ∉ modeBall d R) : ballCurrent L R n x j = x j := by
  unfold ballCurrent
  simp only [BallLimit.extend_of_notMem _ _ hj, smul_zero, MeasureTheory.integral_zero, add_zero]

end BoundaryLayers.RationalLimit
