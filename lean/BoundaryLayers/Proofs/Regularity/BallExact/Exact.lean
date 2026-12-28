/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Limit
import BoundaryLayers.Proofs.Regularity.BallExact.Compare
import all BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import all BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.EnergyCore
import BoundaryLayers.Proofs.Phase.QualitativeRealDepthSpectra.Assembly
import BoundaryLayers.Proofs.Phase.MultiplierEstimateAndKernelAction.KernelAction
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.TangentFourier

/-! Identification of the coefficient limits at a Diophantine normal. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.BallExact

variable {d m : ℕ}
variable {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
variable (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

private theorem contract_normal (b a : Point d) (u : PhaseVec (Fin m)) :
    phaseContract b (phaseNormal a u) = (inner ℝ b a : ℂ) • u := by
  apply PiLp.ext
  intro i
  simp only [phaseContract, phaseNormal, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem tangent_symbol (n : Point d) (k : PhaseMode d) (i j : Fin d) :
    cellSymbol k (tangent n i j) =
      Complex.I * (inner ℝ (project n (phaseFreq k)) (tangent n i j) : ℂ) := by
  have hn : inner ℝ n (tangent n i j) = 0 := by
    simp [tangent, basis, inner_sub_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, mul_comm]
  simp [cellSymbol, phaseFreq, project, inner_sub_left, real_inner_smul_left, hn, mul_comm]

private theorem datum_conormal (w : Fin d → Fin d → Field d m)
    (hw : ∀ i j, TorusSmooth (w i j)) (hv : LiftClass n v)
    (hface : traceFlux A n v = liftTangentDatum n w) (k : PhaseMode d) :
    phaseSlice (traceFlux A n v) k =
      Complex.I • phaseContract (project n (phaseFreq k)) (tangentArray n w k) := by
  rw [hface, (PhaseTangentFourier.proof n v w hv hw k).1, tangentArray]
  let T := phaseContractCLM (m := m) (project n (phaseFreq k))
  rw [← phaseContractCLM_apply]
  change _ = Complex.I • T (∑ i, ∑ j, phaseNormal (tangent n i j) (phaseSlice (w i j) k))
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change cellSymbol k (tangent n i j) • _ = Complex.I • phaseContractCLM _ _
  rw [phaseContractCLM_apply, contract_normal, smul_smul, tangent_symbol]

private theorem unweighted_spectra {ell : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (hell : 0 < ell)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hK : PhaseKernelRep A 1 0 L)
    (hn : Diophantine n) (hv : LiftClass n v) (heq : LiftEquation A n v) :
    ∃ E Q : ℝ → PhaseSeq d (PhaseGrad d m),
      MemLp E 2 depthMeasure ∧ MemLp Q 2 depthMeasure ∧
      (∀ t > 0, ∀ k, E t k = phaseE n v t k) ∧
      (∀ t > 0, ∀ k, Q t k = phaseQ A n v t k) ∧ (∀ t > 0, Q t = L (E t)) := by
  obtain ⟨E, Q, _, _, hEL, hQL, hre, _⟩ :=
    PhaseDepthSpectra.proof A n v hd hm hA ⟨ell, hell, he⟩ hn hv heq 1 0 one_pos
  refine ⟨E, Q, hEL.mono_measure Measure.restrict_le_self, hQL.mono_measure Measure.restrict_le_self,
    ?_, ?_, ?_⟩
  · intro t ht k
    simpa [phaseWeight] using (hre t ht).1 k
  · intro t ht k
    simpa [phaseWeight] using (hre t ht).2 k
  · intro t ht
    exact weightedFluxEq PhaseKernelAction.proof hA hv one_pos hK ht.le _ _ (hre t ht).1 (hre t ht).2

private theorem eventually_active (hn : Diophantine n) {k : PhaseMode d} (hk : k ≠ 0) :
    ∀ᶠ R in atTop, k ∈ activeModes R n :=
  (eventually_ball k).mono fun R hR => (active_iff hn R k).mpr ⟨hR, hk⟩

private theorem tendsto_of_squared_bound {F : Type*} [NormedAddCommGroup F]
    {u : ℕ → F} {x : F} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ R in atTop, ‖u R - x‖ ^ 2 ≤ a R) : Tendsto u atTop (𝓝 x) := by
  have hlim : Tendsto (fun R => u R - x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun R => Real.sqrt (a R))
    · exact h.mono fun R hR => (Real.sqrt_sq (norm_nonneg (u R - x))).symm.le.trans
        (Real.sqrt_le_sqrt hR)
    · simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ha
  simpa only [sub_add_cancel, zero_add] using hlim.add_const x

private theorem dirichlet_limit {ell : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (hell : 0 < ell)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hK : PhaseKernelRep A 1 0 L)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : Diophantine n)
    (f : Field d m) (x : PhaseSeq d (PhaseVec (Fin m)))
    (hs : PhaseSolves A n (.inl f) v) (hx : ∀ k, x k = phaseSlice f k) (k : PhaseMode d) :
    Tendsto (fun R => ballFlux L R n x k) atTop (𝓝 (phaseSlice (traceFlux A n v) k)) := by
  obtain ⟨_, hv, heq, hface⟩ := hs
  by_cases hk : k = 0
  · subst k
    have hz := (PhaseMovingCalculus.proof A n v hA hn.1 hv heq 0).2.2.2.2.2 rfl
    rw [hz]
    have h0 (R : ℕ) : ballFlux L R n x 0 = 0 := by
      unfold ballFlux
      exact extend_off _ (fun h => (active_iff hn R 0).mp h |>.2 rfl)
    simpa only [h0] using (tendsto_const_nhds (x := (0 : PhaseVec (Fin m))))
  obtain ⟨E, Q, hEL, hQL, hE, hQ, hQE⟩ := unweighted_spectra L hd hm hell hA he hK hn hv heq
  let C := phaseP n k * (2 * ‖L‖ ^ 2 * (‖L‖ ^ 2 / ell ^ 2 + 1))
  have hlim : Tendsto (fun R => C * squareIntegral (fun t => tail R (E t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail_limit hEL).const_mul C
  apply tendsto_of_squared_bound hlim
  filter_upwards [eventually_active hn hk] with R hR
  let j : activeModes R n := ⟨k, hR⟩
  let u₀ := arrayRestrict (activeModes R n) _ x
  obtain ⟨z, hz0, hzs, hz, hzL⟩ := forward_trajectory L R n hell hL hn.1 u₀
  have hb (i : activeModes R n) : (z 0).1 i = phaseU n v 0 i.1 := by
    rw [hz0, restrict_at, hx]
    have hEq : phaseU n v 0 = phaseSlice f := by
      unfold phaseU phaseMoving
      simp only [zero_smul, add_zero]
      rw [show (fun y => v (y, 0)) = f from funext hface]
    rw [hEq]
  have h := (compare_layer L hA hn hv heq hell hL hEL hQL hE hQ hQE R hzs hz hzL (Or.inl hb) j).2
  have hout : ballFlux L R n x k = (z 0).2 j := by
    rw [hz0]
    unfold ballFlux
    exact extend_at ((forwardGraph (finiteOps L R n).generator) u₀) j
  rw [hout]
  exact h

private theorem neumann_limit {ell : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (hell : 0 < ell)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hK : PhaseKernelRep A 1 0 L)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : Diophantine n)
    (w : Fin d → Fin d → Field d m) (x : PhaseSeq d (PhaseGrad d m))
    (hs : PhaseSolves A n (.inr w) v) (hx : ∀ k, x k = tangentArray n w k) (k : PhaseMode d) :
    Tendsto (fun R => ballGradient L R n x k) atTop (𝓝 (-tangentialMap n k (phaseU n v 0 k))) := by
  obtain ⟨hw, hv, heq, _, _, _, _, hface⟩ := hs
  by_cases hk : k = 0
  · subst k
    have h0 (R : ℕ) : ballGradient L R n x 0 = 0 := by
      let o := finiteOps L R n
      let u := (forwardGraph o.generator).inverse
        (o.tangent.adjoint (arrayRestrict (modeBall d R) _ x))
      change arrayExtend (modeBall d R) _ (o.tangent u) 0 = 0
      by_cases h : (0 : PhaseMode d) ∈ modeBall d R
      · rw [extend_at _ (⟨0, h⟩ : modeBall d R)]
        exact tangent_off L u ⟨0, h⟩ (fun hh => (active_iff hn R 0).mp hh |>.2 rfl)
      · exact extend_off _ h
    have ht : tangentialMap n 0 (phaseU n v 0 0) = 0 := by
      apply PiLp.ext
      intro a
      simp [tangentialMap, normalMap, phaseFreq_zero, project, phaseNormal]
    simpa only [ht, neg_zero, h0] using (tendsto_const_nhds (x := (0 : PhaseGrad d m)))
  obtain ⟨E, Q, hEL, hQL, hE, hQ, hQE⟩ := unweighted_spectra L hd hm hell hA he hK hn hv heq
  let C := phaseP n k * (‖L‖ ^ 2 / ell ^ 2)
  have hlim : Tendsto (fun R => C * squareIntegral (fun t => tail R (E t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tail_limit hEL).const_mul C
  apply tendsto_of_squared_bound hlim
  filter_upwards [eventually_active hn hk] with R hR
  let j : activeModes R n := ⟨k, hR⟩
  let o := finiteOps L R n
  let X := forwardGraph o.generator
  let xR := arrayRestrict (modeBall d R) _ x
  let u₀ := -X.inverse (o.tangent.adjoint xR)
  obtain ⟨_, hX, _⟩ := graph_data L R n hell hL hn.1
  obtain ⟨z, hz0, hzs, hz, hzL⟩ := forward_trajectory L R n hell hL hn.1 u₀
  have hb (i : activeModes R n) : (z 0).2 i = phaseSlice (traceFlux A n v) i.1 := by
    rw [hz0]
    change X (-X.inverse (o.tangent.adjoint xR)) i = _
    rw [map_neg, ContinuousLinearMap.IsInvertible.self_apply_inverse hX, PiLp.neg_apply,
      tangent_adjoint_at L (active_subset R n)]
    change -(-Complex.I • phaseContract _ (arrayRestrict (modeBall d R) _ x
      (⟨i.1, active_subset R n i.2⟩ : modeBall d R))) = _
    rw [restrict_at, hx, neg_smul, neg_neg]
    exact (datum_conormal w hw hv (funext hface) i.1).symm
  have h := (compare_layer L hA hn hv heq hell hL hEL hQL hE hQ hQE R hzs hz hzL (Or.inr hb) j).1
  have hout : ballGradient L R n x k = -tangentialMap n k ((z 0).1 j) := by
    rw [hz0]
    change arrayExtend (modeBall d R) _ (o.tangent (X.inverse (o.tangent.adjoint xR))) k = _
    rw [extend_at _ (⟨k, active_subset R n hR⟩ : modeBall d R),
      tangent_at L (active_subset R n) _ j]
    change _ = -tangentialMap n k ((-X.inverse (o.tangent.adjoint xR)) j)
    rw [PiLp.neg_apply, map_neg, neg_neg]
  rw [hout, neg_sub_neg, ← map_sub]
  change ‖Complex.I • phaseNormal (project n (phaseFreq k))
    (phaseU n v 0 k - (z 0).1 j)‖ ^ 2 ≤ _
  rw [norm_smul, Complex.norm_I, one_mul, normal_norm, mul_pow, norm_sub_rev]
  change phaseP n k ^ 2 * ‖(z 0).1 j - phaseU n v 0 k‖ ^ 2 ≤ _
  rw [pow_two, mul_assoc]
  change phaseP n k * ‖(z 0).1 j - phaseU n v 0 k‖ ^ 2 ≤
    (‖L‖ ^ 2 / ell ^ 2) * squareIntegral (fun t => tail R (E t)) at h
  change _ ≤ (phaseP n k * (‖L‖ ^ 2 / ell ^ 2)) * squareIntegral (fun t => tail R (E t))
  rw [mul_assoc (phaseP n k) (‖L‖ ^ 2 / ell ^ 2)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg (project n (phaseFreq k)))

end BoundaryLayers.BallExact

namespace BoundaryLayers

public theorem RegBallExact.proof : RegBallExact.Stmt := by
  intro d m ell A L n v hd hell hA he hK hn
  by_cases hm : 0 < m
  · have hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re :=
      unweighted_accretive A he hA L (by
        intro j k x
        simpa [phaseWeight] using hK j k x)
    exact ⟨BallExact.dirichlet_limit L hd hm hell hA he hK hL hn,
      BallExact.neumann_limit L hd hm hell hA he hK hL hn⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    constructor
    · intro f x _ _ k
      have h (R : ℕ) : ballFlux L R n x k = phaseSlice (traceFlux A n v) k := by
        apply PiLp.ext
        intro a
        exact Fin.elim0 a
      simpa only [h] using (tendsto_const_nhds (x := phaseSlice (traceFlux A n v) k))
    · intro w x _ _ k
      let y := -(Complex.I • phaseNormal (project n (phaseFreq k)) (phaseU n v 0 k))
      have h (R : ℕ) : ballGradient L R n x k = y := by
        apply PiLp.ext
        intro a
        exact Fin.elim0 a.2
      simpa only [h] using (tendsto_const_nhds (x := y))

end BoundaryLayers
