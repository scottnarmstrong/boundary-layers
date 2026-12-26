/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts

/-! Tangential boundary symbols, SZ17 L1225–1230, L1421–1428 and SZ16 L2261–2266. -/

open MeasureTheory
open scoped ContDiff BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem tangent_component {u : Field d m} (hu : TorusSmooth u)
    (a : Point d) (α : Fin m) (k : PhaseMode d) :
    cellCoeff (fun y => ((fderiv ℝ u y a α : ℝ) : ℂ)) k =
      cellSymbol k a * cellCoeff (fun y => (u y α : ℂ)) k := by
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj α)
  have hs : TorusSmooth (L ∘ u) :=
    ⟨L.contDiff.comp hu.1, fun y z => congrArg L (hu.2 y z)⟩
  have he (y : Point d) :
      fderiv ℝ (L ∘ u) y a = L (fderiv ℝ u y a) := by
    rw [fderiv_comp y L.differentiableAt (hu.1.differentiable (by simp) y),
      L.fderiv, ContinuousLinearMap.comp_apply]
  have h := TorusFourierDerivative.proof d (L ∘ u) hs a k
  simp_rw [he] at h
  exact h

private theorem tangent_integrable {u : Field d m} (hu : TorusSmooth u)
    (a : Point d) (α : Fin m) (k : PhaseMode d) :
    Integrable (fun y => cellCharacter (-k) y * (fderiv ℝ u y a α : ℂ)) (torus d) := by
  have hd : TorusSmooth (fun y => fderiv ℝ u y a) := by
    refine ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
    intro y z
    have he : (fun x => u (x + lattice z)) = u := funext fun x => hu.2 x z
    change fderiv ℝ u (y + lattice z) a = fderiv ℝ u y a
    rw [← fderiv_comp_add_right, he]
  let L : Value m →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj α)
  have hc := (TorusCharacterCalc.proof d (-k)).1
  have hs : TorusSmooth (fun y => cellCharacter (-k) y * L (fderiv ℝ u y a)) :=
    ⟨hc.1.mul (L.contDiff.comp hd.1), fun y z => by simp only [hc.2 y z, hd.2 y z]⟩
  exact ((TorusSmoothData.proof d _ hs).1 []).2

public theorem PhaseTangentFourier.proof : PhaseTangentFourier.Stmt := by
  intro d m n v w hv hw k
  constructor
  · apply PiLp.ext
    intro α
    simp only [phaseSlice, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp,
      smul_eq_mul]
    rw [← Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) =>
        tangent_component (hw i j) (tangent n i j) α k))]
    unfold liftTangentDatum cellCoeff average
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      intro j _
      exact tangent_integrable (hw i j) (tangent n i j) α k
    · intro i _
      exact integrable_finsetSum _ fun j _ =>
        tangent_integrable (hw i j) (tangent n i j) α k
  · intro a
    simpa [phaseSlice, traceTangents, phaseU, phaseMoving, zero_smul, add_zero, vec]
      using tangent_component (phaseFaceSmooth hv) (tangent n a.1 a.2.1) a.2.2 k

end BoundaryLayers
