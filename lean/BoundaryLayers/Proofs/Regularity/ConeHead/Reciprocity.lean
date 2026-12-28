/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Reciprocity
import BoundaryLayers.Proofs.Phase.PotentialAndFullSignedLayerEstimate.Assembly
import BoundaryLayers.Proofs.Phase.TwoNormalGreenPairing.Assembly
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore

/-! Reciprocity on one face. -/

noncomputable section

namespace BoundaryLayers.ConeHead

variable {d m : ℕ} {ell : ℝ} {A : Coeff d m} {n : Point d}

private theorem layer_bound (hd : 2 ≤ d) (hm : 0 < m) (hA : Elliptic ell A)
    (hs : SmoothCoefficients A) {g : PhaseInput d m} {v : LiftFunction d m}
    (hn : Diophantine n) (hv : PhaseSolves A n g v) (s : ℤ) :
    ∃ B, PhaseLayerBound s n v B := by
  obtain ⟨_, h⟩ := PhaseLayerEstimates.proof d hd
  obtain ⟨r, hr⟩ := h s
  obtain ⟨M, hM, hb⟩ := finiteCoefficient hs r
  obtain ⟨C, _, hC⟩ := hr m ell M hm hA.1 hM
  exact ⟨_, (hC A hs hA hb n g v hn hv).1⟩

private theorem solves_equation {g : PhaseInput d m} {v : LiftFunction d m}
    (hv : PhaseSolves A n g v) : LiftClass n v ∧ LiftEquation A n v := by
  cases g with
  | inl f => exact ⟨hv.2.1, hv.2.2.1⟩
  | inr w => exact ⟨hv.2.1, hv.2.2.1⟩

public theorem phase_reciprocity (hd : 2 ≤ d) (hm : 0 < m) (hA : Elliptic ell A)
    (hs : SmoothCoefficients A) (hn : Diophantine n) {g g' : PhaseInput d m}
    {v w : LiftFunction d m} (hv : PhaseSolves A n g v) (hw : PhaseSolves (adjoint A) n g' w) :
    phasePair (traceFlux A n v) (fun y => w (y, 0)) =
      phasePair (fun y => v (y, 0)) (traceFlux (adjoint A) n w) := by
  obtain ⟨r, hr⟩ := PhaseCrossPair.proof d 0 hd
  obtain ⟨M, hM, hb⟩ := finiteCoefficient hs r
  obtain ⟨C, _, hC⟩ := hr m M hM
  have hadj := CellAdjointCoefficients.proof d m ell A
  obtain ⟨B, hB⟩ := layer_bound hd hm hA hs hn hv (0 + 1)
  obtain ⟨B', hB'⟩ := layer_bound hd hm (hadj.1 hA) (hadj.2.1 hs) hn hw (-0)
  obtain ⟨hvc, hve⟩ := solves_equation hv
  obtain ⟨hwc, hwe⟩ := solves_equation hw
  have h := hC A hs hb n n v w B B' hn hn hvc hve hwc hwe hB hB'
  rw [sub_self n, norm_zero, mul_zero, abs_nonpos_iff] at h
  exact sub_eq_zero.mp h

end BoundaryLayers.ConeHead
