/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletCompare
public import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletCompare
import all BoundaryLayers.Proofs.Regularity.RationalLimit.Compare
import BoundaryLayers.Proofs.Regularity.RationalLimit.ExactSpectra
import all BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import all BoundaryLayers.Proofs.Regularity.BallExact.Compare

/-! The flux comparison for finite Dirichlet layers, obtained from the joint depth comparison. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit BallExact BallLimit

variable {d m : ℕ}

/-- The zero-extended flux of a finite Dirichlet layer. -/
@[expose] public noncomputable def ballDirichletFlux
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (t : ℝ) : PhaseSeq d (PhaseGrad d m) :=
  arrayExtend (modeBall d R) _ ((ballOps L R (activeModes R n) n).flux (ballState L R n x t))

private theorem mode_error_coord {T : Finset (PhaseMode d)}
    {a : ℝ → ModeArray T (PhaseGrad d m)} {Q : ℝ → PhaseSeq d (PhaseGrad d m)}
    (ha : MemLp a 2 depthMeasure) (hQ : MemLp Q 2 depthMeasure) (i : T) :
    squareIntegral (fun t => arrayExtend T _ (a t) i.val - Q t i.val) ≤
      squareIntegral (fun t => a t - arrayRestrict T _ (Q t)) := by
  let P : PhaseSeq d (PhaseGrad d m) →L[ℂ] ModeArray T (PhaseGrad d m) :=
    arrayRestrict T _
  let g : ℝ → ModeArray T (PhaseGrad d m) := fun t => a t - P (Q t)
  have hg : MemLp g 2 depthMeasure := ha.sub (P.comp_memLp' hQ)
  have he (t : ℝ) : arrayExtend T _ (a t) i.val - Q t i.val = g t i := by
    calc
      _ = a t i - Q t i.val := congrArg (fun y : PhaseGrad d m => y - Q t i.val) (extend_at (a t) i)
      _ = a t i - P (Q t) i := congrArg (fun y : PhaseGrad d m => a t i - y) (restrict_at (Q t) i).symm
      _ = g t i := (PiLp.sub_apply _ (a t) (P (Q t)) i).symm
  exact (congrArg squareIntegral (funext he)).le.trans (modal_square_le hg i)

/-- The Dirichlet flux converges modewise in the square depth integral. -/
public theorem dirichlet_flux_compare {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hell : 0 < ell) (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    {n : Point d} (hn : ‖n‖ = 1) {f : Field d m}
    {v : LiftFunction d m} (hv : DirichletLift A n f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    (j : PhaseMode d) :
    MemLp (fun t => phaseQ A n v t j) 2 depthMeasure ∧
      (∀ R, MemLp (fun t => ballDirichletFlux L R n x t j) 2 depthMeasure) ∧
      Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖ballDirichletFlux L R n x t j - phaseQ A n v t j‖ ^ 2)
        atTop (𝓝 0) := by
  obtain ⟨E, Q, hEL, hQL, hE, hQ, hQE⟩ := exact_spectra L hA hL hn hv.1 hv.2.1
  have hQj : MemLp (fun t => phaseQ A n v t j) 2 depthMeasure := by
    refine (RationalLimit.eval_mem hQL j).ae_eq ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hQ t ht j
  have hState (R : ℕ) := state_regular L R n hell hac hn x
  have hFlux (R : ℕ) : MemLp (fun t => ballDirichletFlux L R n x t) 2 depthMeasure :=
    ((arrayExtend (modeBall d R) _).comp (finiteOps L R n).flux).comp_memLp' (hState R).2.2
  refine ⟨hQj, fun R => RationalLimit.eval_mem (hFlux R) j, ?_⟩
  have htail := (tail_limit hEL).const_mul (2 * ‖L‖ ^ 2 * (‖L‖ ^ 2 / ell ^ 2 + 1))
  simp only [mul_zero] at htail
  refine squeeze_zero' (Eventually.of_forall fun R => integral_nonneg fun t => sq_nonneg _) ?_ htail
  filter_upwards [eventually_ball j] with R hRj
  let i : modeBall d R := ⟨j, hRj⟩
  let a := fun t => (finiteOps L R n).flux (ballState L R n x t)
  have ha : MemLp a 2 depthMeasure := (finiteOps L R n).flux.comp_memLp' (hState R).2.2
  have he : (fun t => ballDirichletFlux L R n x t j - phaseQ A n v t j) =ᵐ[depthMeasure]
      (fun t => arrayExtend (modeBall d R) _ (a t) i.val - Q t i.val) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact congrArg (fun q => ballDirichletFlux L R n x t j - q) (hQ t ht j).symm
  change squareIntegral _ ≤ _
  rw [RationalLimit.norm_sq_integral_congr he]
  exact (mode_error_coord ha hQL i).trans ((compare_depth L hA hn hv.1 hv.2.1 hell hac
    hEL hQL hE hQ hQE R (hState R).1 (hState R).2.1 (hState R).2.2
    (Or.inl (dirichlet_face L R hv x hx))).2)

end BoundaryLayers.ConeGreen
