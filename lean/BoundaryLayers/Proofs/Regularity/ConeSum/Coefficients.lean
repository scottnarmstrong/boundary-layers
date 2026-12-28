/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import all BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Expansion.Decay.Forced
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns

/-! Coefficient operators for the dyadic cone slopes. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace BoundaryLayers.ConeSum

variable {d m : ℕ}

/-- Choose the unweighted Fourier multiplier with a coercivity bound. -/
public theorem coefficientOperator {A : Coeff d m} {ell : ℝ}
    (hA : SmoothCoefficients A) (hE : Elliptic ell A) :
    ∃ M L, PhaseAccretive (ell / 2) M L ∧ PhaseKernelRep A 1 0 L := by
  obtain ⟨r, hr⟩ := PhaseWeightedOperator.proof d 0
  obtain ⟨B, hB, hbound⟩ := Decay.exists_coefficientBound hA r
  obtain ⟨M, _, eps, heps, _, hopen⟩ := hr m ell B hE.1 hB
  obtain ⟨L, hL, hrep⟩ := hopen A hE hA hbound eps heps le_rfl
  exact ⟨M, L, hL, fun j k x => by simpa [phaseWeight] using hrep j k x⟩

private theorem coeff_conj (f : Point d → ℝ) (k : PhaseMode d) :
    conj (cellCoeff (fun y => (f y : ℂ)) k) = cellCoeff (fun y => (f y : ℂ)) (-k) := by
  rw [cellCoeff, cellCoeff, average, average, ← integral_conj]
  congr 1
  funext y
  simp [cellCharacter, UnitAddTorus.mFourier_neg]

private theorem kernel_inner (A : Coeff d m) (k : PhaseMode d) (x y : PhaseGrad d m) :
    inner ℂ (phaseKernel A k x) y = inner ℂ x (phaseKernel (adjoint A) (-k) y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, kernel_apply, map_sum, map_mul,
    coeff_conj, adjoint, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The Hilbert space adjoint represents multiplication by the real adjoint tensor. -/
public theorem adjointOperator {A : Coeff d m}
    {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    (hL : PhaseKernelRep A 1 0 L) :
    PhaseKernelRep (adjoint A) 1 0 (ContinuousLinearMap.adjoint L) := by
  classical
  intro j k x
  simp only [phaseWeight, zpow_zero, div_one, one_smul]
  apply ext_inner_right ℂ
  intro y
  rw [← lp.inner_single_right (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left,
    lp.inner_single_left]
  have h := hL k j y
  simp only [phaseWeight, zpow_zero, div_one, one_smul] at h
  rw [h, ← neg_sub j k]
  simpa only [inner_conj_symm] using congrArg conj (kernel_inner A (j - k) y x)

/-- Choose one shifted tensor for every radius and mode, with a common bound. -/
public theorem shiftedFamily {D m : ℕ} {ell M : ℝ}
    (h3 : RegShiftedTensor.Stmt)
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (he : 0 < ell) (hL : PhaseAccretive ell M L)
    {A : Coeff (D + 1) m} {χ χstar : Corrector (D + 1) m} {H : Tensor (D + 1) m}
    (hA : SmoothCoefficients A) (hrep : PhaseKernelRep A 1 0 L) (hcell : HasCells A χ χstar H) :
    ∃ (M' : ℝ) (T : ℕ → PhaseMode (D + 1) → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m),
      (∀ R j, PhaseAccretive ell M' (T R j)) ∧
      (∀ R j, j ∈ modeBall (D + 1) R → ShiftedTensor L R j (T R j)) ∧
      PhaseAccretive ell M' (tensorMap H) ∧ ∀ j, Tendsto (fun R => T R j) atTop (𝓝 (tensorMap H)) := by
  obtain ⟨M', hM'⟩ := h3 (D + 1) m ell M he
  obtain ⟨hex, hlim⟩ := hM' L hL
  have hf (R : ℕ) (j : PhaseMode (D + 1)) :
      ∃ T, PhaseAccretive ell M' T ∧ (j ∈ modeBall (D + 1) R → ShiftedTensor L R j T) := by
    by_cases hj : j ∈ modeBall (D + 1) R
    · obtain ⟨T, hT, hacc, _⟩ := hex R j hj
      exact ⟨T, hacc, fun _ => hT⟩
    · obtain ⟨R', hR'⟩ := exists_nat_ge ‖lattice j‖
      obtain ⟨T, _, hacc, _⟩ := hex R' j (Ball.modeBall_mem.mpr hR')
      exact ⟨T, hacc, fun h => (hj h).elim⟩
  choose T hT hg using hf
  refine ⟨M', T, hT, hg, (hlim A χ χstar H 0 (T · 0) hA hrep hcell (hg · 0)).1, ?_⟩
  exact fun j => (hlim A χ χstar H j (T · j) hA hrep hcell (hg · j)).2

end BoundaryLayers.ConeSum
