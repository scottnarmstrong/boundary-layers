/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Polynomially weighted absolute Fourier sums. -/

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d : ℕ} {ι : Type} [Fintype ι]

public theorem smooth_complex_component {u : Point d → Vec ι} (hu : TorusSmooth u) (i : ι) :
    TorusSmooth (fun x => (u x i : ℂ)) := by
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  exact ⟨L.contDiff.comp hu.1, fun x z => congrArg L (hu.2 x z)⟩

public theorem summable_phaseSlice {u : Point d → Vec ι} (hu : TorusSmooth u) (r : ℕ) :
    Summable (fun k : PhaseMode d => cellWeight k ^ r * ‖phaseSlice u k‖) := by
  have hc (i : ι) : Summable (fun k : PhaseMode d =>
      cellWeight k ^ r * ‖cellCoeff (fun x => (u x i : ℂ)) k‖) := by
    have hs := smooth_complex_component hu i
    obtain ⟨B, -, hB⟩ := (TorusSmoothData.proof d _ hs).2 (r + d + 2)
    obtain ⟨C, -, hC⟩ := TorusFourierDecay.proof d r
    exact (hC _ B hs hB).1
  let b (k : PhaseMode d) := ∑ i, cellWeight k ^ r * ‖cellCoeff (fun x => (u x i : ℂ)) k‖
  have hb : Summable b := summable_sum fun i _ => hc i
  apply hb.of_nonneg_of_le (fun _ => by unfold cellWeight; positivity)
  intro k
  dsimp [b]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold cellWeight; positivity)
  let V := EuclideanSpace.basisFun ι ℂ
  calc
    ‖phaseSlice u k‖ = ‖∑ i, V.repr (phaseSlice u k) i • V i‖ :=
      congrArg norm (V.sum_repr _).symm
    _ ≤ ∑ i, ‖V.repr (phaseSlice u k) i • V i‖ := norm_sum_le _ _
    _ = _ := by simp [V, phaseSlice, norm_smul]

end BoundaryLayers.SlowSolutionProof
