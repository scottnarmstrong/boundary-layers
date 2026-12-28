/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.ModalSlice
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Fourier formulas for the differentiated periodic pullback. -/

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d : ℕ} {ι : Type} [Fintype ι]

@[expose] public def stripDeriv (n e : Point d) (i : Fin d)
    (v : Point d × ℝ → Vec ι) (z : Point d × ℝ) : Vec ι :=
  fderiv ℝ v z ((-e i) • n, -n i)

public theorem phaseSlice_stripDeriv {v : Point d × ℝ → Vec ι}
    (hv : SmoothNear (cylinder d) v) (hvP : ∀ t ≥ 0, Periodic (fun y => v (y, t)))
    (n e : Point d) (i : Fin d) (k : PhaseMode d) {t : ℝ} (ht : 0 ≤ t) (α : ι) :
    phaseSlice (fun y => stripDeriv n e i v (y, t)) k α =
      (-(e i : ℂ)) * (cellSymbol k n * phaseSlice (fun y => v (y, t)) k α) -
        (n i : ℂ) * ((deriv fun s => phaseSlice (fun y => v (y, s)) k) t) α := by
  let w (z : Point d × ℝ) := fderiv ℝ v z (n, 0)
  let u (z : Point d × ℝ) := fderiv ℝ v z (0, 1)
  have hw : TorusSmooth (fun y => w (y, t)) :=
    TailAux.sliceSmooth (TailAux.nearDirection hv _) (TailAux.directionPeriodic hv hvP _) ht
  have hu : TorusSmooth (fun y => u (y, t)) :=
    TailAux.sliceSmooth (TailAux.nearDirection hv _) (TailAux.directionPeriodic hv hvP _) ht
  have hpoint (y : Point d) :
      stripDeriv n e i v (y, t) α = (-e i) * w (y, t) α + (-n i) * u (y, t) α := by
    have heq : (((-e i) • n, -n i) : Point d × ℝ) =
        (-e i) • (n, 0) + (-n i) • (0, 1) := by
      simp [Prod.smul_mk, Prod.add_def]
    unfold stripDeriv
    rw [heq, map_add, map_smul, map_smul]
    rfl
  let f : Fin 2 → Point d → ℝ := ![fun y => w (y, t) α, fun y => u (y, t) α]
  have hf (j : Fin 2) : TorusSmooth (f j) := by
    fin_cases j
    · exact ⟨(EuclideanSpace.proj α : Vec ι →L[ℝ] ℝ).contDiff.comp hw.1,
        fun y z => congrArg (fun a : Vec ι => a α) (hw.2 y z)⟩
    · exact ⟨(EuclideanSpace.proj α : Vec ι →L[ℝ] ℝ).contDiff.comp hu.1,
        fun y z => congrArg (fun a : Vec ι => a α) (hu.2 y z)⟩
  have hlin := coeff_real_linear ![-e i, -n i] f hf k
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f, Complex.ofReal_neg] at hlin
  change cellCoeff (fun y => (stripDeriv n e i v (y, t) α : ℂ)) k = _
  simp only [hpoint]
  rw [hlin]
  change (- (e i : ℂ)) * phaseSlice (fun y => w (y, t)) k α +
    (- (n i : ℂ)) * phaseSlice (fun y => u (y, t)) k α = _
  dsimp only [w, u]
  rw [phaseSlice_theta_deriv hv k ht (hvP t ht), (phaseSlice_hasDerivAt hv k ht).deriv]
  ring

end BoundaryLayers.SlowSolutionProof
