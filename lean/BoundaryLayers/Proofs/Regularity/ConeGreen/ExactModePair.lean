/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.ModalDepth
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Fourier representation of a depth-derivative and flux pairing on a phase slice. -/

namespace BoundaryLayers.ConeGreen

variable {d m : ℕ}

/-- The real part of the modal pairing sums to the physical phase average. -/
public theorem exact_mode_pair_hasSum {A : Coeff d m} (hA : SmoothCoefficients A)
    {n w : Point d} (hn : ‖n‖ = 1) {u v : LiftFunction d m}
    (hu : LiftClass n u) (hv : LiftClass n v) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : PhaseMode d =>
      (inner ℂ ((Complex.I * (phaseA n j : ℂ)) • phaseU n u t j -
        phaseContractCLM n (phaseE n u t j)) (phaseContract w (phaseQ A n v t j))).re)
      (average fun θ => inner ℝ (fderiv ℝ u (θ, t) (n, 1)) (∑ i, w i • liftFlux A n v i (θ, t))) := by
  let D := fun z => fderiv ℝ u z (n, 1)
  let Q := fun z => ∑ i, w i • liftFlux A n v i z
  have hD : TorusSmooth (fun θ => D (θ, t)) := ⟨
    contDiff_iff_contDiffAt.mpr fun θ =>
      (RationalLayer.smoothAt (RationalLayer.direction_smooth hu.1 (n, 1))
        (z := (θ, t)) ht.le).comp θ (contDiffAt_id.prodMk contDiffAt_const),
    RationalLayer.direction_periodic hu.2.1 (n, 1) t ht⟩
  have hq (i : Fin d) := RationalLayer.slice_smooth (TailAux.fluxNear hA hv i)
    (TailAux.fluxPeriodic hA hv i) ht.le
  have hQ : TorusSmooth (fun θ => Q (θ, t)) := by
    refine ⟨ContDiff.sum fun i _ => (hq i).1.const_smul (w i), fun θ j => ?_⟩
    change (∑ i, w i • liftFlux A n v i (θ + lattice j, t)) = _
    exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) ((hq i).2 θ j)
  have hs := moving_parseval_pair n t hD hQ
  refine hs.congr_fun fun j => ?_
  rw [show phaseMoving n D t j = _ from phase_fixedDepth_eq hn hu j ht.le,
    show phaseMoving n Q t j = _ from phase_flux_contract hA hv j ht]

end BoundaryLayers.ConeGreen
