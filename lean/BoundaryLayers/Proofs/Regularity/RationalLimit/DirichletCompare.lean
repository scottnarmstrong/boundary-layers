/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletEnergy
import BoundaryLayers.Proofs.Regularity.RationalLimit.ExactSpectra
import all BoundaryLayers.Proofs.Regularity.RationalLimit.Compare
import all BoundaryLayers.Proofs.Regularity.BallExact.Arrays

/-! Convergence of finite Dirichlet gradients in the depth norm. -/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallExact BallLimit

variable {d m : ℕ}

private theorem eval_mem {u : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hu : MemLp u 2 depthMeasure) (j : PhaseMode d) :
    MemLp (fun t => u t j) 2 depthMeasure :=
  (lp.evalCLM (𝕜 := ℂ) (E := fun _ : PhaseMode d => PhaseGrad d m) (p := 2) j).comp_memLp' hu

private theorem dirichlet_face {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) {n : Point d} {f : Field d m} {v : LiftFunction d m}
    (hv : DirichletLift A n f v) (x : PhaseSeq d (PhaseVec (Fin m)))
    (hx : ∀ j, x j = phaseSlice f j) (i : activeModes R n) :
    (ballState L R n x 0).1 i = phaseU n v 0 i.1 := by
  have h0 : (ballState L R n x 0).1 = arrayRestrict _ _ x := by simp [ballState]
  have hu : phaseU n v 0 = phaseSlice f := by
    unfold phaseU phaseMoving
    simp only [zero_smul, add_zero]
    rw [show (fun θ => v (θ,0)) = f from funext hv.2.2]
  rw [h0, restrict_at, hx, hu]

private theorem finite_error_coord (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (k : modeBall d R)
    (E : PhaseSeq d (PhaseGrad d m)) (t : ℝ) :
    ((finiteOps L R n).gradient (ballState L R n x t) - arrayRestrict (modeBall d R) _ E) k =
      ballDirichletGradient L R n x t k.1 - E k.1 := by
  rw [PiLp.sub_apply, restrict_at]
  have hF : ballDirichletGradient L R n x t k.1 =
      (finiteOps L R n).gradient (ballState L R n x t) k := extend_at _ k
  rw [hF]

private theorem norm_sq_integral_congr {g g' : ℝ → PhaseGrad d m}
    (h : g =ᵐ[depthMeasure] g') : squareIntegral g = squareIntegral g' :=
  integral_congr_ae (h.mono fun _ h' => congrArg (fun w : PhaseGrad d m => ‖w‖ ^ 2) h')

private theorem mode_error_integral (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (j : PhaseMode d)
    (hj : j ∈ modeBall d R) {v : LiftFunction d m}
    {E : ℝ → PhaseSeq d (PhaseGrad d m)} (hE : ∀ t > 0, ∀ j, E t j = phaseE n v t j)
    (hEL : MemLp E 2 depthMeasure) (hzL : MemLp (ballState L R n x) 2 depthMeasure) :
    let g := fun t => (finiteOps L R n).gradient (ballState L R n x t) -
      arrayRestrict (modeBall d R) _ (E t)
    squareIntegral (fun t => ballDirichletGradient L R n x t j - phaseE n v t j) ≤ squareIntegral g := by
  intro g
  let k : modeBall d R := ⟨j, hj⟩
  let P := arrayRestrict (modeBall d R) (PhaseGrad d m)
  let grad := (finiteOps L R n).gradient
  have hp : MemLp (P ∘ E) 2 depthMeasure := P.comp_memLp' hEL
  have hgrad : MemLp (grad ∘ ballState L R n x) 2 depthMeasure := grad.comp_memLp' hzL
  have hg : MemLp g 2 depthMeasure := hgrad.sub hp
  have hpoint : (fun t => g t k) =ᵐ[depthMeasure]
      (fun t => ballDirichletGradient L R n x t j - phaseE n v t j) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (finite_error_coord L R n x k (E t) t).trans
      (congrArg (fun q => ballDirichletGradient L R n x t j - q) (hE t ht j))
  have heq := norm_sq_integral_congr hpoint.symm
  rw [heq]
  exact modal_square_le hg k

private theorem mode_error {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hell : 0 < ell) (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (hA : SmoothCoefficients A) {n : Point d} (hn : ‖n‖ = 1) {f : Field d m}
    {v : LiftFunction d m} (hv : DirichletLift A n f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    {E Q : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hEL : MemLp E 2 depthMeasure) (hQL : MemLp Q 2 depthMeasure)
    (hE : ∀ t > 0, ∀ j, E t j = phaseE n v t j)
    (hQ : ∀ t > 0, ∀ j, Q t j = phaseQ A n v t j)
    (hQE : ∀ t > 0, Q t = L (E t)) (R : ℕ) (j : PhaseMode d)
    (hRj : j ∈ modeBall d R) :
    (∫ t in Ioi (0 : ℝ), ‖ballDirichletGradient L R n x t j - phaseE n v t j‖ ^ 2) ≤
      (‖L‖ ^ 2 / ell ^ 2) * squareIntegral (fun t => tail R (E t)) := by
  obtain ⟨hs, hd, hm⟩ := state_regular L R n hell hac hn x
  have hb := dirichlet_face L R hv x hx
  have harray := (compare_depth L hA hn hv.1 hv.2.1 hell hac hEL hQL hE hQ hQE R
    hs hd hm (Or.inl hb)).1
  exact (mode_error_integral L R n x j hRj hE hEL hm).trans harray

public theorem dirichlet_mode_compare {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hell : 0 < ell) (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    {n : Point d} (hn : ‖n‖ = 1) {f : Field d m}
    {v : LiftFunction d m} (hv : DirichletLift A n f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    (j : PhaseMode d) :
    MemLp (fun t => phaseE n v t j) 2 (volume.restrict (Ioi 0)) ∧
      (∀ R, MemLp (fun t => ballDirichletGradient L R n x t j) 2 (volume.restrict (Ioi 0))) ∧
      Tendsto (fun R => ∫ t in Ioi (0 : ℝ),
        ‖ballDirichletGradient L R n x t j - phaseE n v t j‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨E, Q, hEL, hQL, hE, hQ, hQE⟩ := exact_spectra L hA hL hn hv.1 hv.2.1
  have hEj : MemLp (fun t => phaseE n v t j) 2 depthMeasure := by
    apply (eval_mem hEL j).ae_eq
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hE t ht j
  have hR (R : ℕ) := state_regular L R n hell hac hn x
  have hGrad R : MemLp (fun t => ballDirichletGradient L R n x t) 2 depthMeasure := by
    exact ((arrayExtend (modeBall d R) _).comp
      (finiteOps L R n).gradient).comp_memLp' (hR R).2.2
  refine ⟨hEj, fun R => eval_mem (hGrad R) j, ?_⟩
  have htail := (tail_limit hEL).const_mul (‖L‖ ^ 2 / ell ^ 2)
  simp only [mul_zero] at htail
  refine squeeze_zero' (Eventually.of_forall fun R => integral_nonneg fun t => sq_nonneg _)
    ?_ htail
  filter_upwards [eventually_ball j] with R hRj
  exact mode_error L hell hac hA hn hv x hx hEL hQL hE hQ hQE R j hRj

end BoundaryLayers.RationalLimit
