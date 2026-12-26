/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Layers
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Cell.CylinderFlux.Main
import BoundaryLayers.Proofs.Lift.MainFamilies.Main

/-! Adjoint Neumann cell layers, NOTE §2.
SZ16 L2243–2266 and L3510–3524, SZ17 L1292–1306, SLN L1956–2002.
The negative half skew potential supplies the fixed tangential primitives.

-/

open Set MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem coeff_mono {A : Coeff d m} {k k' : ℕ} {M : ℝ}
    (h : CoefficientBound k' M A) (hk : k ≤ k') : CoefficientBound k M A :=
  fun r hr => h r (hr.trans hk)

private theorem torus_smul (u : Field d m) (hu : TorusSmooth u) (a : ℝ) :
    TorusSmooth (fun x => a • u x) :=
  ⟨hu.1.const_smul a, fun x k => congrArg (a • ·) (hu.2 x k)⟩

private theorem jet_smul (u : Field d m) {k : ℕ} {B : ℝ}
    (h : CellJetBound k B u) (a : ℝ) :
    CellJetBound k (‖a‖ * B) (fun x => a • u x) := by
  have he (w : List (Fin d)) : cellDerivs w (fun x => a • u x) = fun x => a • cellDerivs w u x := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [cellDerivs, ih, derivCoord]
      funext x
      change fderiv ℝ (a • cellDerivs w u) x (basis i) = _
      rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply]
  intro w hw x
  rw [he w, norm_smul]
  exact mul_le_mul_of_nonneg_left (h w hw x) (norm_nonneg _)

private theorem face_tangent_congr (n : Point d) {v u : LiftFunction d m}
    (he : EqOn v u (cylinder d)) : traceTangents n v = traceTangents n u := by
  have he' : (fun θ => v (θ, 0)) = fun θ => u (θ, 0) := funext fun θ => he (show (θ, (0 : ℝ)) ∈ cylinder d from by
      change (0 : ℝ) ≤ 0
      exact le_rfl)
  unfold traceTangents
  rw [he']

public theorem TraceCellNeumann.of_inputs (hPhase : TraceNeumannLipschitz.Stmt) : TraceCellNeumann.Stmt := by
  classical
  intro d hd
  obtain ⟨k, hk⟩ := hPhase d hd
  let s := k+1
  refine ⟨k+2*d+7, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨C, hC, hphase⟩ := hk m ell M hm hell hM
  obtain ⟨B, hB, hb⟩ := CellFluxDefectBounds.proof d m (s+d+3) ell M hell hM
  obtain ⟨D, hD, hp⟩ := CellFluxPotential.proof d m
  let R := D s * B
  have hR : 0 < R := mul_pos (hD s) hB
  refine ⟨C*R, mul_pos hC hR, ?_⟩
  intro A χ χstar H hEll hSmooth hCoef hCells n n' V V' hv hv' j β
  have hAdj := CellAdjointCoefficients.proof d m ell A
  have hcoefAdj := hAdj.2.2 _ _ hCoef
  have hχ := hCells.2.1
  obtain ⟨Φ, hΦ, hΦjet⟩ := hp (adjoint A) χstar (hAdj.2.1 hSmooth) hχ
  have hdef := hb (adjoint A) χstar (hAdj.1 hEll) (hAdj.2.1 hSmooth)
    (coeff_mono hcoefAdj (by dsimp [s]; omega)) hχ
  let w : Fin d → Fin d → Field d m := fun i l θ => (-1 / 2 : ℝ) • Φ l i j β θ
  have hprim (i l : Fin d) : TorusSmooth (w i l) ∧ CellJetBound (k+1) R (w i l) := by
    have hs : TorusSmooth (Φ l i j β) := ⟨(hΦ.1 l i j β).1, (hΦ.1 l i j β).2.1⟩
    refine ⟨torus_smul _ hs _, ?_⟩
    have hj := jet_smul _ (hΦjet s B hdef l i j β) (-1 / 2 : ℝ)
    intro ws hws x
    refine (hj ws hws x).trans ?_
    change ‖(-1 / 2 : ℝ)‖ * R ≤ R
    norm_num [Real.norm_eq_abs]
    linarith
  have hdatum (a : Point d) : liftTangentDatum a w = neumannLiftDatum A H χstar a j β := by
    funext θ
    rw [CellNeumannLiftDatum.proof d m A χ χstar H Φ hCells hΦ a θ j β]
    unfold liftTangentDatum w
    have hf (i l : Fin d) :
        fderiv ℝ (fun θ => (-1 / 2 : ℝ) • Φ l i j β θ) θ =
          (-1 / 2 : ℝ) • fderiv ℝ (Φ l i j β) θ :=
      fderiv_fun_const_smul ((hΦ.1 l i j β).1.differentiable (by simp) θ) _
    simp_rw [hf, smul_apply, Finset.smul_sum]
  have hex (a : Point d) (ha : Diophantine a) : ∃ U, NeumannLayers A H χstar a U :=
    LiftNeumannLayers.proof d m hd hm A ell χ χstar H hSmooth hEll hCells a ha
  choose U hU using hex
  let W : Point d → LiftFunction d m := fun a => if ha : Diophantine a then U a ha j β else 0
  have hW' (a : Point d) (ha : Diophantine a) : NeumannLift (adjoint A) a (neumannLiftDatum A H χstar a j β) (W a) := by
    simpa [W, ha] using ((hU a ha).2 j β).1
  have hW (a : Point d) (ha : Diophantine a) : NeumannLift (adjoint A) a (liftTangentDatum a w) (W a) :=
    hdatum a ▸ hW' a ha
  have hWn : EqOn (W n) (V j β) (cylinder d) := (hv.2 j β).2 _ (hW' n hv.1)
  have hWn' : EqOn (W n') (V' j β) (cylinder d) := (hv'.2 j β).2 _ (hW' n' hv'.1)
  have he := hphase (adjoint A) w R W (hAdj.1 hEll) (hAdj.2.1 hSmooth)
    (coeff_mono hcoefAdj (by omega)) hprim hW n n' hv.1 hv'.1
  rwa [face_tangent_congr _ hWn, face_tangent_congr _ hWn'] at he

end BoundaryLayers
