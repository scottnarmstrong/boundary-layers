/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.Pairings
import BoundaryLayers.Proofs.Regularity.BallExact.Exact
import BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.TangentFourier
import all BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests
import all BoundaryLayers.Proofs.Phase.WeightedPhasePairings.SlicePair

/-! Fourier representation of the Neumann face pairing. -/

noncomputable section

open MeasureTheory Filter Topology

namespace BoundaryLayers.ConeSum

variable {d m : ℕ}

private theorem datumSmooth {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) (n : Point d) :
    TorusSmooth (liftTangentDatum n w) := by
  have hs (i j : Fin d) := direction_smooth (hw i j) (tangent n i j)
  refine ⟨?_, fun θ k => ?_⟩
  · unfold liftTangentDatum
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hs i j).1
  · unfold liftTangentDatum
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hs i j).2 θ k

private theorem tangent_orthogonal (n : Point d) (i j : Fin d) :
    inner ℝ n (tangent n i j) = 0 := by
  simp only [tangent, inner_sub_right, real_inner_smul_right, basis, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real]
  ring

private theorem tangent_dot_project (n z : Point d) (i j : Fin d) :
    inner ℝ (project n z) (tangent n i j) = inner ℝ z (tangent n i j) := by
  simp [project, inner_sub_left, real_inner_smul_left, tangent_orthogonal]

private theorem contract_normal (z t : Point d) (x : PhaseVec (Fin m)) :
    phaseContract z (phaseNormal t x) = (inner ℝ z t : ℂ) • x := by
  ext α
  simp only [phaseContract, phaseNormal, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem contract_tangent (n : Point d) (w : Fin d → Fin d → Field d m)
    (k : PhaseMode d) :
    Complex.I • phaseContract (project n (phaseFreq k)) (tangentArray n w k) =
      ∑ i, ∑ j, cellSymbol k (tangent n i j) • phaseSlice (w i j) k := by
  have hC (x : PhaseGrad d m) :
      (phaseContractCLM (project n (phaseFreq k))) x =
        phaseContract (project n (phaseFreq k)) x := phaseContractCLM_apply _ _
  unfold tangentArray
  rw [← hC, map_sum]
  simp only [map_sum, Finset.smul_sum]
  simp_rw [hC, contract_normal, tangent_dot_project, smul_smul]
  simp [cellSymbol, phaseFreq, real_inner_smul_left, mul_comm]

/-- At a good normal, the finite-gradient pairing tends to the flux tested against the layer trace. -/
public theorem neumannPair {ell : ℝ} {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    {w w' : Fin d → Fin d → Field d m}
    {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    {x y T : PhaseSeq d (PhaseGrad d m)}
    (hd : 2 ≤ d) (he : Elliptic ell A) (hs : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    (hn : Diophantine n) (hw : ∀ i j, TorusSmooth (w i j)) (hw' : ∀ i j, TorusSmooth (w' i j))
    (hv : NeumannLift A n (liftTangentDatum n w) v)
    (hx : ∀ k, x k = tangentArray n w k) (hy : ∀ k, y k = tangentArray n w' k)
    (hT : Tendsto (fun R : ℕ => ballGradient L R n x) atTop (𝓝 T)) :
    (inner ℂ y T).re = phasePair (liftTangentDatum n w') (fun θ => v (θ, 0)) := by
  have htr := slice_smooth hv.1.1 hv.1.2.1 (le_refl (0 : ℝ))
  have hg := datumSmooth hw' n
  obtain ⟨g, hg', _⟩ := smoothArray hg
  obtain ⟨u, hu', _⟩ := smoothArray htr
  have hEq (k : PhaseMode d) :
      T k = -(BallExact.tangentialMap n k (u k)) := by
    have hk := (RegBallExact.proof d m ell A L n v hd he.1 hs he hL hn).2 w x ⟨hw, hv⟩ hx k
    let ev := lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 k
    have h := tendsto_nhds_unique (ev.continuous.continuousAt.tendsto.comp hT) hk
    change T k = _ at h
    simpa [BallExact.tangentialMap, phaseU, phaseMoving, hu', normalMap] using h
  rw [← realPair hg htr hg' hu']
  have hpair (k : PhaseMode d) : inner ℂ (y k) (T k) = inner ℂ (g k) (u k) := by
    rw [hEq, inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left,
      BallExact.tangentialMap_adjoint, neg_smul, inner_neg_left, neg_neg, hy, hg']
    rw [contract_tangent]
    exact congrArg (fun a => inner ℂ a (u k))
      ((PhaseTangentFourier.proof n v w' hv.1 hw' k).1.symm)
  simp only [lp.inner_eq_tsum, hpair]

end BoundaryLayers.ConeSum
