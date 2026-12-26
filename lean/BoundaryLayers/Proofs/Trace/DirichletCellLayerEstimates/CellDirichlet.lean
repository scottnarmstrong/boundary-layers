/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Layers
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Lift.MainFamilies.Main
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction

/-! Adjoint Dirichlet column estimates. NOTE §2, AKMP L819–829 and
L1598–1607, SZ17 L642–659.  -/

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

private theorem face_flux_congr (A : Coeff d m) (n : Point d) {v u : LiftFunction d m}
    (hv : LiftClass n v) (hu : LiftClass n u) (he : EqOn v u (cylinder d)) :
    traceFlux A n v = traceFlux A n u := by
  funext θ
  have hz : (θ, (0 : ℝ)) ∈ cylinder d := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have dif {w : LiftFunction d m} (hs : LiftClass n w) : DifferentiableAt ℝ w (θ, 0) := by
    obtain ⟨U, hU, hsub, hc⟩ := hs.1
    exact (hc.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
  have h : fderiv ℝ v (θ, 0) = fderiv ℝ u (θ, 0) := by
    rw [← (dif hv).fderivWithin (cylinder_uniqueDiff d _ hz),
      ← (dif hu).fderivWithin (cylinder_uniqueDiff d _ hz)]
    exact fderivWithin_congr' he hz
  simp only [traceFlux, dataFaceFlux, liftFlux, liftDeriv, h]

public theorem TraceCellDirichlet.of_inputs (hPhase : TraceDirichletLipschitz.Stmt) : TraceCellDirichlet.Stmt := by
  classical
  intro d hd
  obtain ⟨k, hk⟩ := hPhase d hd
  refine ⟨k+d+3, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨C, hC, hphase⟩ := hk m ell M hm hell hM
  obtain ⟨B, hB, hc⟩ := CellCorrectorBounds.proof d m (k+1) ell M hell hM
  refine ⟨C*B, mul_pos hC hB, ?_⟩
  intro A χstar hEll hSmooth hCoef hχ n n' V V' hn hn' hv hv' j β
  have hAdj := CellAdjointCoefficients.proof d m ell A
  have hcoefAdj : CoefficientBound (k+d+3) M (adjoint A) := hAdj.2.2 _ _ hCoef
  have hcorrect := hc (adjoint A) χstar (hAdj.1 hEll) (hAdj.2.1 hSmooth)
    (coeff_mono hcoefAdj (by omega)) hχ j β
  have htorus : TorusSmooth (χstar j β) := ⟨(hχ j β).1, (hχ j β).2.1⟩
  have hdatum : TorusSmooth (fun θ => -χstar j β θ) := by
    simpa using torus_smul _ htorus (-1)
  have hjet : CellJetBound (k+1) B (fun θ => -χstar j β θ) := by
    simpa using jet_smul _ hcorrect (-1)
  have hex (a : Point d) (ha : Diophantine a) : ∃ U, DirichletLayers A χstar a U :=
    LiftDirichletLayers.proof d m hd hm A ell χstar hSmooth hEll hχ a ha.1
  choose U hU using hex
  let W : Point d → LiftFunction d m := fun a => if ha : Diophantine a then U a ha j β else 0
  have hW (a : Point d) (ha : Diophantine a) : DirichletLift (adjoint A) a (fun θ => -χstar j β θ) (W a) := by
    simpa [W, ha] using ((hU a ha).2 j β).1
  have hWn : EqOn (W n) (V j β) (cylinder d) := (hv.2 j β).2 _ (hW n hn)
  have hWn' : EqOn (W n') (V' j β) (cylinder d) := (hv'.2 j β).2 _ (hW n' hn')
  have he := hphase (adjoint A) (fun θ => -χstar j β θ) B W (hAdj.1 hEll) (hAdj.2.1 hSmooth)
    (coeff_mono hcoefAdj (by omega)) hdatum hjet hW n n' hn hn'
  rwa [face_flux_congr _ _ (hW n hn).1 (hv.2 j β).1.1 hWn,
    face_flux_congr _ _ (hW n' hn').1 (hv'.2 j β).1.1 hWn'] at he

end BoundaryLayers
