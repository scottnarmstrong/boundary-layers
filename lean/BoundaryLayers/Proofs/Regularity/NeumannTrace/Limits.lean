/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Finite
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Depth
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import all BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannCompare
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import all BoundaryLayers.Proofs.Regularity.BallExact.Compare
import BoundaryLayers.Proofs.Regularity.ConeSum.Current

/-! Matching the finite trace and tangential gradient to their layer limits. -/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.NeumannTrace

open RationalLimit BallExact BallLimit ContinuousLinearMap

variable {d m : ℕ}

public theorem poleTrace_limit {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hell : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) w j)
    {j : PhaseMode d} (hj : j ≠ 0) :
    Tendsto (fun R => poleTrace L R (direction k) x j) atTop
      (𝓝 (phaseSlice (fun θ => v (θ,0)) j)) := by
  let n := direction k
  have hn := direction_norm hk
  let f := fun θ => v (θ, 0)
  have hDir : DirichletLift A n f v := ⟨hv.1, hv.2.1, fun _ => rfl⟩
  obtain ⟨hi, hfinite, hlim⟩ := gradient_integral_limit L hell hacc hA he hL hk hw hv x hx j
  dsimp only at hi hfinite hlim
  let P := phaseContractCLM (m := m) n
  let a := ∫ t in Ioi (0 : ℝ), phaseRotation n j t • phaseE n v t j
  have hex := (exact_mode_integral hDir hn j hi).2
  dsimp only at hex
  have heq : (∫ t in Ioi (0 : ℝ), -P (phaseRotation n j t • phaseE n v t j)) = -P a := by
    rw [integral_neg, P.integral_comp_comm hi]
  change Tendsto (fun t => phaseSlice (fun θ => v (θ,t)) j) atTop (𝓝 (phaseSlice f j + _)) at hex
  rw [heq] at hex
  have hz := trace_limit_zero hv hj hex
  have hpa : P a = phaseSlice f j := by
    exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)).symm
  have hform (R : ℕ) :
      poleTrace L R n x j =
        P (∫ t in Ioi (0 : ℝ), phaseRotation n j t • finiteGradient L R n x t j) := by
    have hfi : IntegrableOn (fun t => phaseRotation n j t • finiteGradient L R n x t j) (Ioi 0) := hfinite R
    rw [← P.integral_comp_comm hfi, poleTrace, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    have hst := neumann_state_as_dirichlet L R n x hell hacc.2 hn
    let o := ballOps L R (activeModes R n) n
    let u := o.generator
    let p := arrayExtend (activeModes R n) (PhaseVec (Fin m))
      ((forwardGraph u).inverse (-o.tangent.adjoint (arrayRestrict _ _ x)))
    have hs : ballFluxState L R n x = ballState L R n p := hst
    change -(phaseRotation n j t • arrayExtend (modeBall d R) _
      (o.slope (ballFluxState L R n x t)) j) =
      P (phaseRotation n j t • arrayExtend (modeBall d R) _
        (o.gradient (ballFluxState L R n x t)) j)
    rw [hs, map_smul, finite_tail_slope L R n hn p hell hacc.2, smul_neg, neg_neg]
    rfl
  have ht := ((P.continuous.tendsto a).comp hlim).congr (fun R => (hform R).symm)
  rw [hpa] at ht
  exact ht

public theorem good_output_mode {A : Coeff d m} {ell : ℝ} {n : Point d}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hd : 2 ≤ d) (he : Elliptic ell A) (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    (hn : Diophantine n) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A n (liftTangentDatum n w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray n w j) (j : PhaseMode d) :
    Tendsto (fun R => ballGradient L R n x j) atTop
      (𝓝 (-Complex.I • phaseNormal (project n (phaseFreq j)) (phaseSlice (fun θ => v (θ,0)) j))) := by
  have h := (RegBallExact.proof d m ell A L n v hd he.1 hA he hL hn).2 w x ⟨hw, hv⟩ hx j
  simpa [BallExact.tangentialMap, phaseU, phaseMoving, normalMap, neg_smul] using h

public theorem rational_output_mode {A : Coeff d m} {ε M : ℝ} {n : Point d}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hell : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    (hn : ‖n‖ = 1) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {v : LiftFunction d m} (hv : NeumannLift A n (liftTangentDatum n w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray n w j) (j : PhaseMode d) :
    Tendsto (fun R => ballGradient L R n x j) atTop
      (𝓝 (-Complex.I • phaseNormal (project n (phaseFreq j)) (phaseSlice (fun θ => v (θ,0)) j))) := by
  by_cases hj : project n (phaseFreq j) = 0
  · have h0 (R : ℕ) : ballGradient L R n x j = 0 := by
      rw [ballGradient_mode, hj, BallLimit.phaseNormal_zero_left, smul_zero]
    simp only [h0, hj, BallLimit.phaseNormal_zero_left, smul_zero, tendsto_const_nhds]
  have hjp := norm_pos_iff.mpr hj
  obtain ⟨hf, hg, hcmp⟩ := gradient_mode_compare L hell hacc hA hL hn hw hv x hx j
  have hcmp' := hcmp.const_mul ‖project n (phaseFreq j)‖
  rw [mul_zero] at hcmp'
  apply tendsto_of_squared_bound hcmp'
  filter_upwards [eventually_ball j] with R hR
  let z := ballFluxState L R n x
  let i : activeModes R n := ⟨j, mem_active.mpr ⟨hR, hj⟩⟩
  let Z := fun t => (z t).1 i
  let U := fun t => phaseU n v t j
  let g := fun t => finiteGradient L R n x t j - phaseE n v t j
  obtain ⟨hs, hd, hm⟩ := neumann_state_regular L R n hell hacc.2 hn x
  obtain ⟨hu, _, hE, _⟩ := PhaseMovingCalculus.proof A n v hA hn hv.1 hv.2.1 j
  let U₀ := ModeArray (activeModes R n) (PhaseVec (Fin m))
  let P : U₀ × U₀ →L[ℂ] PhaseVec (Fin m) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : activeModes R n => PhaseVec (Fin m)) i).comp (ContinuousLinearMap.fst ℂ U₀ U₀)
  have hZ : SmoothNear (Ici (0 : ℝ)) Z := finite_proj_smooth P hs
  have heq (t : ℝ) (ht : 0 ≤ t) :
      g t = Complex.I • phaseNormal (phaseFreq j) (Z t - U t) - phaseNormal n (deriv (fun t => Z t - U t) t) := by
    have hd' := ((nearDeriv hZ ht).sub (nearDeriv hu ht)).deriv
    change deriv (fun t => Z t - U t) t = _ at hd'
    rw [hd']
    change finiteGradient L R n x t j - phaseE n v t j = _
    have hG : finiteGradient L R n x t j = Complex.I • phaseNormal (phaseFreq j) (Z t) -
        phaseNormal n (deriv Z t) := by
      rw [finiteGradient, extend_at _ (⟨j, hR⟩ : modeBall d R)]
      exact finite_gradient_coord L R n hd i t
    have hE' : phaseE n v t j = Complex.I • phaseNormal (phaseFreq j) (U t) - phaseNormal n (deriv U t) :=
      hE t ht
    rw [hG, hE']
    change _ = Complex.I • normalMap (phaseFreq j) (Z t - U t) -
      normalMap n (deriv Z t - deriv U t)
    rw [map_sub, map_sub, smul_sub]
    change Complex.I • phaseNormal (phaseFreq j) (Z t) - phaseNormal n (deriv Z t) -
      (Complex.I • phaseNormal (phaseFreq j) (U t) - phaseNormal n (deriv U t)) =
      Complex.I • phaseNormal (phaseFreq j) (Z t) - Complex.I • phaseNormal (phaseFreq j) (U t) -
        (phaseNormal n (deriv Z t) - phaseNormal n (deriv U t))
    abel
  have hb := (gradient_trace n (phaseFreq j) hn _ (smoothNear_sub hZ hu) g ((hg R).sub hf) heq).2
  rw [ballGradient_mode, extend_of_mem _ _ i.2, ← smul_sub]
  change ‖-Complex.I • (normalMap (project n (phaseFreq j)) (Z 0) -
      normalMap (project n (phaseFreq j)) (phaseSlice (fun θ => v (θ,0)) j))‖ ^ 2 ≤ _
  have hU : U 0 = phaseSlice (fun θ => v (θ,0)) j := by simp [U, phaseU, phaseMoving]
  rw [← hU, ← map_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, Ball.normal_norm, mul_pow, pow_two]
  convert mul_le_mul_of_nonneg_left hb hjp.le using 1
  ring

end BoundaryLayers.NeumannTrace
