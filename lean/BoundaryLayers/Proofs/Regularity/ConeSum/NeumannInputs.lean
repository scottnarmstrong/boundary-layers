/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.Pairings
import all BoundaryLayers.Proofs.Regularity.KernelNeumann.Main
import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import all BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.WeightedEnergy
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

/-! The linear dependence of the Neumann input on the normal. -/

noncomputable section

open Filter Topology

namespace BoundaryLayers.ConeSum

open KernelNeumann

variable {d m : ℕ}

public abbrev TangentIndex (d : ℕ) := Fin d × Fin d × Bool

/-- The normal coefficients in the fixed-array formula. -/
public def tangentCoeff (a : TangentIndex d) : Point d →L[ℝ] ℝ :=
  if a.2.2 then EuclideanSpace.proj a.1 else -EuclideanSpace.proj a.2.1

private theorem tangentCoeff_eq (a : TangentIndex d) (n : Point d) :
    tangentCoeff a n = inputCoeff n a := by
  unfold tangentCoeff inputCoeff
  split <;> rfl

/-- A fixed array for each normal coefficient, with rapid decay in mode. -/
public theorem tangentInputs {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) :
    ∃ x : TangentIndex d → PhaseSeq d (PhaseGrad d m),
      (∀ n k, (∑ a, tangentCoeff a n • x a : PhaseSeq d (PhaseGrad d m)) k = tangentArray n w k) ∧
      (∀ a s, ModeSobolev s (x a)) ∧
      ∀ n s, ModeSobolev s (∑ a, tangentCoeff a n • x a : PhaseSeq d (PhaseGrad d m)) := by
  have hA (a : TangentIndex d) (s : ℤ) :=
    (PhaseSpectrumParseval.proof (w a.1 a.2.1) (hw a.1 a.2.1)).2.2 1 s one_pos
  choose u hu _ using hA
  let x (a : TangentIndex d) := spectrumNormal a (u a 0)
  have hx (a : TangentIndex d) (k : PhaseMode d) :
      x a k = phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k) := by
    change phaseNormal (inputBasis a) (u a 0 k) = _
    rw [hu]
    simp [phaseWeight]
  have hweight (a : TangentIndex d) (s : ℤ) (k : PhaseMode d) :
      spectrumNormal a (u a s) k = phaseWeight 1 s k • x a k := by
    change phaseNormal (inputBasis a) (u a s k) = _
    rw [hu, hx]
    apply PiLp.ext
    intro j
    change (inputBasis a j.1 : ℂ) * (phaseWeight 1 s k • phaseSlice (w a.1 a.2.1) k) j.2 =
      (phaseWeight 1 s k • phaseNormal (inputBasis a) (phaseSlice (w a.1 a.2.1) k)) j
    simp only [PiLp.smul_apply, phaseNormal, Complex.real_smul]
    ring
  refine ⟨x, ?_, fun a s => ?_, fun n s => ?_⟩
  · intro n k
    rw [← fixed_array x hx n k]
    simp only [tangentCoeff_eq]
    rfl
  · exact sq_summable (hweight a s)
  · let us : PhaseSeq d (PhaseGrad d m) := ∑ a, tangentCoeff a n • spectrumNormal a (u a s)
    have hs : PhaseRep 1 s (⇑(∑ a, tangentCoeff a n • x a : PhaseSeq d (PhaseGrad d m))) us := by
      intro k
      simp only [us, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, hweight,
        Finset.smul_sum, smul_comm (tangentCoeff _ n)]
    exact sq_summable hs

end BoundaryLayers.ConeSum
