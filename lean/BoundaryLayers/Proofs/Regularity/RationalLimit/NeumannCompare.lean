/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannState
import BoundaryLayers.Proofs.Regularity.RationalLimit.ExactSpectra
import all BoundaryLayers.Proofs.Regularity.RationalLimit.Compare
import all BoundaryLayers.Proofs.Regularity.BallExact.Arrays

/-! Convergence of finite Neumann fluxes in the depth norm. -/

open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallExact BallLimit

variable {d m : ℕ}

private theorem eval_mem {u : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hu : MemLp u 2 depthMeasure) (j : PhaseMode d) :
    MemLp (fun t => u t j) 2 depthMeasure :=
  (lp.evalCLM (𝕜 := ℂ) (E := fun _ : PhaseMode d => PhaseGrad d m) (p := 2) j).comp_memLp' hu

@[expose] public section

/-- The zero-extended flux of the finite Neumann solution. -/
def ballNeumannFlux (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (t : ℝ) :
    PhaseSeq d (PhaseGrad d m) :=
  arrayExtend (modeBall d R) _ ((ballOps L R (activeModes R n) n).flux (ballFluxState L R n x t))

end

private theorem neumann_state_regular
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) {ell : ℝ} (hell : 0 < ell)
    (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (x : PhaseSeq d (PhaseGrad d m)) :
    ContDiff ℝ ∞ (ballFluxState L R n x) ∧
      (∀ t, HasDerivAt (ballFluxState L R n x)
        ((ballOps L R (activeModes R n) n).generator (ballFluxState L R n x t)) t) ∧
      MemLp (ballFluxState L R n x) 2 depthMeasure := by
  rw [neumann_state_as_dirichlet L R n x hell hac hn]
  exact state_regular L R n hell hac hn _

private theorem finite_error_coord (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (k : modeBall d R)
    (E : PhaseSeq d (PhaseGrad d m)) (t : ℝ) :
    ((finiteOps L R n).flux (ballFluxState L R n x t) - arrayRestrict (modeBall d R) _ E) k =
      ballNeumannFlux L R n x t k.1 - E k.1 := by
  rw [PiLp.sub_apply, restrict_at]
  have hF : ballNeumannFlux L R n x t k.1 =
      (finiteOps L R n).flux (ballFluxState L R n x t) k := extend_at _ k
  rw [hF]

private theorem norm_sq_integral_congr {g g' : ℝ → PhaseGrad d m}
    (h : g =ᵐ[depthMeasure] g') : squareIntegral g = squareIntegral g' :=
  integral_congr_ae (h.mono fun _ h' => congrArg (fun w : PhaseGrad d m => ‖w‖ ^ 2) h')

private theorem mode_error_integral (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (j : PhaseMode d)
    (hj : j ∈ modeBall d R) {A : Coeff d m} {v : LiftFunction d m}
    {Q : ℝ → PhaseSeq d (PhaseGrad d m)} (hQ : ∀ t > 0, ∀ j, Q t j = phaseQ A n v t j)
    (hQL : MemLp Q 2 depthMeasure) (hzL : MemLp (ballFluxState L R n x) 2 depthMeasure) :
    let g := fun t => (finiteOps L R n).flux (ballFluxState L R n x t) -
      arrayRestrict (modeBall d R) _ (Q t)
    squareIntegral (fun t => ballNeumannFlux L R n x t j - phaseQ A n v t j) ≤ squareIntegral g := by
  intro g
  let k : modeBall d R := ⟨j, hj⟩
  let P := arrayRestrict (modeBall d R) (PhaseGrad d m)
  let grad := (finiteOps L R n).flux
  have hp : MemLp (P ∘ Q) 2 depthMeasure := P.comp_memLp' hQL
  have hgrad : MemLp (grad ∘ ballFluxState L R n x) 2 depthMeasure := grad.comp_memLp' hzL
  have hg : MemLp g 2 depthMeasure := hgrad.sub hp
  have hpoint : (fun t => g t k) =ᵐ[depthMeasure]
      (fun t => ballNeumannFlux L R n x t j - phaseQ A n v t j) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (finite_error_coord L R n x k (Q t) t).trans
      (congrArg (fun q => ballNeumannFlux L R n x t j - q) (hQ t ht j))
  have heq := norm_sq_integral_congr hpoint.symm
  rw [heq]
  exact modal_square_le hg k

private theorem mode_error {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hell : 0 < ell) (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (hA : SmoothCoefficients A) {n : Point d} (hn : ‖n‖ = 1) {w : Fin d → Fin d → Field d m} (hw : ∀ i j,
        TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A n (liftTangentDatum n w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray n w j)
    {E Q : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hEL : MemLp E 2 depthMeasure) (hQL : MemLp Q 2 depthMeasure)
    (hE : ∀ t > 0, ∀ j, E t j = phaseE n v t j)
    (hQ : ∀ t > 0, ∀ j, Q t j = phaseQ A n v t j)
    (hQE : ∀ t > 0, Q t = L (E t)) (R : ℕ) (j : PhaseMode d)
    (hRj : j ∈ modeBall d R) :
    (∫ t in Ioi (0 : ℝ), ‖ballNeumannFlux L R n x t j - phaseQ A n v t j‖ ^ 2) ≤
      (2 * ‖L‖ ^ 2 * (‖L‖ ^ 2 / ell ^ 2 + 1)) * squareIntegral (fun t => tail R (E t)) := by
  obtain ⟨hs, hd, hm⟩ := neumann_state_regular L R n hell hac hn x
  have hb := neumann_state_face L R n hw hv x hx
  have harray := (compare_depth L hA hn hv.1 hv.2.1 hell hac hEL hQL hE hQ hQE R
    hs hd hm (Or.inr hb)).2
  exact (mode_error_integral L R n x j hRj hQ hQL hm).trans harray

public theorem neumann_mode_compare {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hell : 0 < ell) (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    {n : Point d} (hn : ‖n‖ = 1) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A n (liftTangentDatum n w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray n w j)
    (j : PhaseMode d) :
    MemLp (fun t => phaseQ A n v t j) 2 (volume.restrict (Ioi 0)) ∧
      (∀ R, MemLp (fun t => ballNeumannFlux L R n x t j) 2 (volume.restrict (Ioi 0))) ∧
      Tendsto (fun R => ∫ t in Ioi (0 : ℝ),
        ‖ballNeumannFlux L R n x t j - phaseQ A n v t j‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨E, Q, hEL, hQL, hE, hQ, hQE⟩ := exact_spectra L hA hL hn hv.1 hv.2.1
  have hEj : MemLp (fun t => phaseQ A n v t j) 2 depthMeasure := by
    apply (eval_mem hQL j).ae_eq
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hQ t ht j
  have hR (R : ℕ) := neumann_state_regular L R n hell hac hn x
  have hGrad R : MemLp (fun t => ballNeumannFlux L R n x t) 2 depthMeasure := by
    exact ((arrayExtend (modeBall d R) _).comp
      (finiteOps L R n).flux).comp_memLp' (hR R).2.2
  refine ⟨hEj, fun R => eval_mem (hGrad R) j, ?_⟩
  have htail := (tail_limit hEL).const_mul (2 * ‖L‖ ^ 2 * (‖L‖ ^ 2 / ell ^ 2 + 1))
  simp only [mul_zero] at htail
  refine squeeze_zero' (Eventually.of_forall fun R => integral_nonneg fun t => sq_nonneg _)
    ?_ htail
  filter_upwards [eventually_ball j] with R hRj
  exact mode_error L hell hac hA hn hw hv x hx hEL hQL hE hQ hQE R j hRj

end BoundaryLayers.RationalLimit
