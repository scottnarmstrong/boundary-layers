/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.EnergySeries
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts
import all BoundaryLayers.Proofs.Expansion.WeightedEnergy.Kernel
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

/-! Synthesis of the differentiated Neumann test from its Sobolev spectra. -/

open scoped ENNReal Topology
open Filter MeasureTheory ContinuousLinearMap

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ} {ι : Type} [Fintype ι]

private theorem conjugate_character (j : PhaseMode d) (x : Point d) :
    star (cellCharacter j x) = cellCharacter (-j) x := by
  exact (WeightedEnergy.character_neg j x).symm

private theorem conjugate_slice (f : Point d → Vec ι) (j : PhaseMode d) (i : ι) :
    star (phaseSlice f j i) = phaseSlice f (-j) i := by
  change star (cellCoeff (fun x => (f x i : ℂ)) j) = cellCoeff (fun x => (f x i : ℂ)) (-j)
  change (starRingEnd ℂ) (cellCoeff (fun x => (f x i : ℂ)) j) = _
  unfold cellCoeff average
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (starRingEnd ℂ) (cellCharacter (-j) x * (f x i : ℂ)) = _
    rw [map_mul, show (starRingEnd ℂ) (cellCharacter (-j) x) = cellCharacter (- -j) x
      from conjugate_character (-j) x, Complex.conj_ofReal]

/-- The derivative of a real phase family analytic in every Sobolev norm is the
Fourier spectrum of a smooth periodic field. -/
public theorem analyticFamily_derivative_field {f : ℝ → Point d → Vec ι}
    {η₀ : ℝ} (hf : AnalyticFamily η₀ (fun η => phaseSlice (f η))) :
    ∃ g : Point d → Vec ι, TorusSmooth g ∧
      ∀ j, HasDerivAt (fun η => phaseSlice (f η) j) (phaseSlice g j) η₀ := by
  obtain ⟨X, hX, hXeq⟩ := hf 0
  let b : PhaseMode d → PhaseVec ι := fun j => deriv X η₀ j
  have hb (j : PhaseMode d) : HasDerivAt (fun η => phaseSlice (f η) j) (b j) η₀ := by
    let E := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec ι) 2 j).restrictScalars ℝ
    have h := E.hasFDerivAt.comp_hasDerivAt η₀ hX.differentiableAt.hasDerivAt
    exact h.congr_of_eventuallyEq (hXeq.mono fun η hη => by
      change phaseSlice (f η) j = X η j
      simpa [phaseWeight] using (hη j).symm)
  have hB (s : ℕ) : ∃ B : PhaseSeq d (PhaseVec ι),
      ∀ j, B j = (phaseWeight 1 s j : ℂ) • b j := by
    obtain ⟨Y, hY, hYeq⟩ := hf s
    refine ⟨deriv Y η₀, fun j => ?_⟩
    let E := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec ι) 2 j).restrictScalars ℝ
    let M := ((phaseWeight 1 s j : ℂ) • ContinuousLinearMap.id ℂ (PhaseVec ι)).restrictScalars ℝ
    have h := E.hasFDerivAt.comp_hasDerivAt η₀ hY.differentiableAt.hasDerivAt
    have h' := M.hasFDerivAt.comp_hasDerivAt η₀ (hb j)
    exact (h.congr_of_eventuallyEq (hYeq.mono fun η hη => (hη j).symm)).unique h'
  obtain ⟨p, hp, _⟩ := PhaseWeightFacts.proof d
  have hp' : Summable (fun j : PhaseMode d => (cellWeight j ^ p)⁻¹) := by
    simpa [cellWeight, phaseWeight, zpow_neg, zpow_natCast] using hp
  have hsum (r : ℕ) (i : ι) : Summable (fun j : PhaseMode d => cellWeight j ^ r * ‖b j i‖) := by
    obtain ⟨B, hB⟩ := hB (r + p)
    refine (hp'.mul_left ‖B‖).of_nonneg_of_le (fun j => by unfold cellWeight; positivity) fun j => ?_
    have hj := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) B j)
    rw [hB, norm_smul, Complex.norm_real, phaseWeight, zpow_natCast, one_mul] at hj
    change |cellWeight j ^ (r + p)| * ‖b j‖ ≤ ‖B‖ at hj
    have hw : 0 < cellWeight j := by unfold cellWeight; positivity
    rw [abs_of_nonneg (pow_nonneg hw.le _), pow_add] at hj
    have h := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (b j) i)
      (show 0 ≤ cellWeight j ^ r by positivity)
    refine h.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw p)]
    convert hj using 1
    ring
  have hstar (j : PhaseMode d) (i : ι) : star (b j i) = b (-j) i := by
    let π : PhaseVec ι →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
    let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
    have h := (C.comp π).hasFDerivAt.comp_hasDerivAt η₀ (hb j)
    have h' := π.hasFDerivAt.comp_hasDerivAt η₀ (hb (-j))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun η => (conjugate_slice (f η) j i).symm)).unique h'
  let z (i : ι) (x : Point d) := ∑' j, b j i * cellCharacter j x
  have hz (i : ι) := TorusFourierSynthesis.proof d (fun j => b j i) (fun r => hsum r i)
  have hreal (i : ι) (x : Point d) : star (z i x) = z i x := by
    change (starRingEnd ℂ) (z i x) = z i x
    unfold z
    rw [Complex.conj_tsum, ← (Equiv.neg (PhaseMode d)).tsum_eq]
    apply tsum_congr
    intro j
    rw [Equiv.neg_apply, map_mul]
    change star (b (-j) i) * star (cellCharacter (-j) x) = _
    rw [conjugate_character, hstar, neg_neg]
  let g : Point d → Vec ι := fun x => vec fun i => (z i x).re
  refine ⟨g, ⟨(contDiff_piLp 2).2 fun i => Complex.reCLM.contDiff.comp (hz i).1.1,
    fun y k => ?_⟩, ?_⟩
  · apply PiLp.ext
    intro i
    exact congrArg Complex.re ((hz i).1.2 y k)
  · intro j
    have h : phaseSlice g j = b j := by
      apply PiLp.ext
      intro i
      have he : (fun x => ((z i x).re : ℂ)) = z i :=
        funext fun x => Complex.conj_eq_iff_re.mp (hreal i x)
      change cellCoeff (fun x => ((z i x).re : ℂ)) j = b j i
      rw [he]
      exact (hz i).2.1 j
    rw [h]
    exact hb j

end BoundaryLayers.DenseKinks
