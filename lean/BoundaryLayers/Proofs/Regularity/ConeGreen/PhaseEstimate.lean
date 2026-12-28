/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.PhasePart
import BoundaryLayers.Proofs.Regularity.SlowSolution.ModalSlice
import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus
import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletCompare
import BoundaryLayers.Proofs.Regularity.BallSlope.Flows

/-! Measurability and uniform bounds for the potential part. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit

variable {d m : ℕ}

public theorem exact_phase_measurable {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) (j : PhaseMode d) :
    AEStronglyMeasurable (exactPhasePart n v j) (volume.restrict (Ioi (0 : ℝ))) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  unfold exactPhasePart
  exact ((continuousWithinAt_const (b := Complex.I * (phaseA n j : ℂ))).smul
    (SlowSolutionProof.phaseSlice_hasDerivAt hv.1 j ht.le).continuousAt.continuousWithinAt)

public theorem finite_phase_measurable
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (j : PhaseMode d) :
    AEStronglyMeasurable (finitePhasePart L R n x j) (volume.restrict (Ioi (0 : ℝ))) := by
  have hG : Continuous (fun t => ballDirichletGradient L R n x t j) := by
    have hS : Continuous (ballState L R n x) := by
      exact continuous_iff_continuousAt.mpr fun t => (BallSlope.evolve_deriv _ _ t).continuousAt
    exact (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j).continuous.comp ((arrayExtend _ _).continuous.comp
      (((ballOps L R (activeModes R n) n).gradient).continuous.comp hS))
  have hI : Continuous (fun t => -phaseContractCLM n
      (phaseRotation n j t • ballDirichletGradient L R n x t j)) :=
    ((phaseContractCLM n).continuous.comp ((continuous_phaseRotation n j).smul hG)).neg
  unfold finitePhasePart dirichlet_pole_potential
  exact ((continuous_const (y := Complex.I * (phaseA n j : ℂ))).smul (continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hI.intervalIntegrable a b) 0))).aestronglyMeasurable

public theorem phase_part_exact_bound {u : ℝ → PhaseVec (Fin m)} {uR : ℕ → ℝ → PhaseVec (Fin m)}
    {M : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hE : ∀ R t, 0 ≤ t → ‖uR R t - u t‖ ≤ e R)
    (hM : ∀ R t, 0 ≤ t → ‖uR R t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) : ‖u t‖ ≤ M := by
  apply ge_of_tendsto (by simpa only [add_zero] using he.const_add M)
  exact Eventually.of_forall fun R => by
    have h := norm_sub_le (uR R t) (uR R t - u t)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (hM R t ht) (hE R t ht))

end BoundaryLayers.ConeGreen
