/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Reciprocity
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.MainFamilies.Main
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Calculus

/-! NOTE §6, AKMP L819–838 and SZ16 L1039–1061. -/

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

private theorem zeroFlux {d m : ℕ} : LiftFluxData (0 : Fin d → LiftFunction d m) := by
  refine fun i => ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ _ _ => rfl,
    fun r => ?_⟩
  change MemLp (iteratedFDeriv ℝ r (fun _ : Point d × ℝ => (0 : Value m))) 2 (cylinderMeasure d)
  rw [iteratedFDeriv_fun_zero]
  exact MemLp.zero' (α := Point d × ℝ) (ε := (Point d × ℝ) [×r]→L[ℝ] Value m)
    (p := 2) (μ := cylinderMeasure d)

private theorem diffOnCylinder {d m : ℕ} {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) {z : Point d × ℝ} (hz : 0 ≤ z.2) :
    DifferentiableAt ℝ v z := by
  obtain ⟨U, ho, hsub, hd⟩ := hv
  exact (hd.contDiffAt (ho.mem_nhds (hsub hz))).differentiableAt (by simp)

-- Solve the lifted problems for smooth Dirichlet traces and tangential Neumann primitives.
public theorem PhaseInputSolve.proof : PhaseInputSolve.Stmt := by
  intro d m ell hd hm hell A n hA he hn
  obtain ⟨M, hM, hbound⟩ := RateCoefficientFinite.proof A 0 hA
  obtain ⟨_, _, hsolve⟩ := LiftForcedSolve.proof d 0 hd m ell M hell hM.le
  constructor
  · intro g hg
    obtain ⟨v, hv, _⟩ := hsolve A he hA hbound .dirichlet n hn.1
      (by simp) g 0 hg (by simp) zeroFlux
    refine ⟨v, hg, ?_⟩
    simpa [LiftForced, DirichletLift, LiftEquation, zeroFlux] using hv
  · intro w hw
    obtain ⟨_, _, hZ⟩ := LiftTangentExtension.proof d m
    obtain ⟨Z, hZD, _, hZdiv, hZface, _⟩ := hZ n hn.1 w hw
    obtain ⟨v, hv, _⟩ := hsolve A he hA hbound .conormal n hn.1
      (fun _ => hn) 0 Z ⟨contDiff_const, fun _ _ => rfl⟩ (fun _ => rfl) hZD
    have hclass := hv.2.1
    have hEq : LiftEquation A n v := by
      intro θ t ht
      have heq := hv.2.2.1 θ t ht
      have hsub (i : Fin d) : liftDeriv n i (fun z => liftFlux A n v i z - Z i z) (θ,t) =
          liftDeriv n i (liftFlux A n v i) (θ,t) - liftDeriv n i (Z i) (θ,t) := by
        have hF := diffOnCylinder (DataComparisonAux.flux_smooth hA n
          ⟨hclass.1, hclass.2.1⟩ i).smooth (z := (θ,t)) ht.le
        have hZi := diffOnCylinder (hZD i).1 (z := (θ,t)) ht.le
        unfold liftDeriv
        rw [fderiv_fun_sub hF hZi]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => hsub i), Finset.sum_sub_distrib,
        hZdiv θ t ht, sub_zero] at heq
      exact heq
    obtain ⟨hb, hg⟩ := LiftNeumannClass.proof d m hd hm A ell hA he n hn v hclass hEq
    refine ⟨v, hw, hclass, hEq, hb, hg, hv.2.2.2.1, hv.2.2.2.2.1, ?_⟩
    intro θ
    have hface := hv.2.2.2.2.2 θ
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hface
    exact hface.trans (hZface θ)

end BoundaryLayers
