/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Spectra
import all BoundaryLayers.Proofs.Phase.QualitativeRealDepthSpectra.DepthSpectra
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import all BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.EnergyCore
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.KernelAction
import all BoundaryLayers.Proofs.Lift.ForcedProfiles.ForcedProfiles

/-! The exact square-integrable gradient and flux spectra. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.RationalLimit

open DataComparisonAux

variable {d m : ℕ}

public theorem exact_spectra {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    (hn : ‖n‖ = 1) (hv : LiftClass n v) (heq : LiftEquation A n v) :
    ∃ E Q : ℝ → PhaseSeq d (PhaseGrad d m),
      MemLp E 2 (volume.restrict (Ioi 0)) ∧ MemLp Q 2 (volume.restrict (Ioi 0)) ∧
        (∀ t > 0, ∀ k, E t k = phaseE n v t k) ∧
        (∀ t > 0, ∀ k, Q t k = phaseQ A n v t k) ∧ (∀ t > 0, Q t = L (E t)) := by
  let f := TailAux.grad (n := n) v
  have hu : CylinderSmooth v := ⟨hv.1, hv.2.1⟩
  have hf : CylinderSmooth f := by
    let E := fun i => hu.direction (DataComparisonAux.direction n i)
    refine ⟨?_, ?_⟩
    · exact stack_near (fun i => ⟨(E i).smooth, (E i).periodic, hv.2.2 i⟩)
    · intro t ht y z
      apply PiLp.ext
      intro a
      exact congrArg (fun u : Value m => u a.2) ((E a.1).periodic t ht y z)
  have hc (k : PhaseMode d) : ContinuousOn (fun t => phaseE n v t k) (Ioi 0) := by
    obtain ⟨hU, _, hE, _⟩ := PhaseMovingCalculus.proof A n v hA hn hv heq k
    have hu' : ContinuousOn (fun t => phaseU n v t k) (Ioi 0) := by
      intro t ht
      exact (smoothNear_at hU (show t ∈ Ici 0 from le_of_lt ht)).continuousAt.continuousWithinAt
    have hd' : ContinuousOn (deriv (fun t => phaseU n v t k)) (Ioi 0) := by
      intro t ht
      exact ((smoothNear_at hU (show t ∈ Ici 0 from le_of_lt ht)).derivWithin
        (m := 0) (by simp)).continuousAt.continuousWithinAt
    apply (((normalContinuous (m := m) (phaseFreq k)).comp_continuousOn hu').const_smul Complex.I |>.sub
      ((normalContinuous (m := m) n).comp_continuousOn hd')).congr
    intro t ht
    exact hE t (le_of_lt ht)
  obtain ⟨E, hElp, hE⟩ := moving_spectrum_mem hf (TailAux.gradMem hv) n hc
  refine ⟨E, fun t => L (E t), hElp, L.comp_memLp' hElp, hE, ?_, fun _ _ => rfl⟩
  intro t ht k
  have hre : PhaseRep 1 0 (phaseSlice (fun y => f (y + t • n,t))) (E t) := by
    intro j
    simpa [phaseWeight, phaseMoving] using hE t ht j
  have hh := PhaseKernelAction.proof A 1 0 hA one_pos L hL
    (fun y => f (y + t • n,t)) (gradientSliceSmooth hv ht.le) (E t) hre k
  simp only [phaseWeight, zpow_zero, one_smul] at hh
  rw [hh]
  congr 1
  funext y
  ext a
  simp [actOnGradient, liftFlux, f, TailAux.grad, liftStack, vec]

end BoundaryLayers.RationalLimit
