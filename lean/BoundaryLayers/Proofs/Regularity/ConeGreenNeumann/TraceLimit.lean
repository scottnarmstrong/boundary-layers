/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.DatumDerivative
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.PoleState
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.PotentialDecay
import BoundaryLayers.Proofs.Regularity.ConeGreen.ModalDepth
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import all BoundaryLayers.Proofs.Regularity.ConeSum.NeumannPair
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import all BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis
import BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import Mathlib.Analysis.Normed.Group.Tannery

/-! Convergence of the trace pairings against the differentiated Neumann data. -/

open Filter Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball ConeGreen RationalLimit

variable {D m : ℕ}
variable {k : PhaseMode (D + 1)}
variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {F : ∀ R, FastFamily (D + 1) m R}

local notation "ν" => direction k

private theorem pole_value_eq (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    {ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L) (hk : k ≠ 0)
    (R : ℕ) (j : nonzeroModes (D + 1) R) :
    (F R).value ν j = finitePolePotential L R ν x j 0 := by
  have hp := (hF R).pole_potential hk hε hacc j 0
  simpa only [FastFamily.state, BallSlope.evolve_zero, phaseRotation, mul_zero, Complex.ofReal_zero,
    neg_zero, Complex.exp_zero, one_smul] using hp

public theorem trace_pair_limit {A : Coeff (D + 1) m}
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hk : k ≠ 0) {g : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction (D + 1) m} (hv : NeumannLift A ν (liftTangentDatum ν g) v)
    (hx : ∀ j, x j = tangentArray ν g j)
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    {b : Field (D + 1) m} (hb : TorusSmooth b) (hb0 : phaseSlice b 0 = 0) :
    Tendsto (fun R => (inner ℂ (datumModes R b) ((F R).value ν)).re) atTop
      (𝓝 (average fun θ => inner ℝ (b θ) (v (θ, 0)))) := by
  let uR := fun R j => arrayExtend (nonzeroModes (D + 1) R) _ ((F R).value ν) j
  let u := fun j => phaseSlice (fun θ => v (θ, (0 : ℝ))) j
  let a := fun R j => (inner ℂ (phaseSlice b j) (uR R j)).re
  let a₀ := fun j => (inner ℂ (phaseSlice b j) (u j)).re
  have hlim (j : PhaseMode (D + 1)) : Tendsto (fun R => a R j) atTop (𝓝 (a₀ j)) := by
    by_cases hj : j = 0
    · simp only [a, a₀, hj, hb0, inner_zero_left, Complex.zero_re]
      exact tendsto_const_nhds
    obtain ⟨e, hElim, hE⟩ := finitePolePotential_limit L hε hacc hA he hL hk hg hv x hx hj
    have hu : Tendsto (fun R => uR R j) atTop (𝓝 (u j)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hElim
      filter_upwards [BallExact.eventually_ball j] with R hjR
      have hm := mem_nonzeroModes.mpr ⟨hj, mem_modeBall_norm hjR⟩
      rw [show uR R j = (F R).value ν ⟨j, hm⟩ from by simp only [uR, Ball.extend_apply, dite_eq_left hm],
        pole_value_eq hF hε hacc hk]
      exact hE R 0 le_rfl
    exact (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner hu)
  obtain ⟨C, c, hC, _, hB⟩ := finitePolePotential_decay L hε hacc hA he hL hk hg x hx
  have hbound (R : ℕ) (j : PhaseMode (D + 1)) : ‖uR R j‖ ≤ C := by
    by_cases hj : j ∈ nonzeroModes (D + 1) R
    · simp only [uR, Ball.extend_apply, dite_eq_left hj, pole_value_eq hF hε hacc hk]
      simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using hB R j 0 le_rfl
    · simp only [uR, Ball.extend_apply, dite_eq_right hj, norm_zero]
      exact hC
  obtain ⟨K, hK, hbB⟩ := mode_rapid b hb (D + 1 + 2)
  let W := fun j : PhaseMode (D + 1) => ((1 + ‖lattice j‖) ^ (D + 1 + 2))⁻¹
  have hW : Summable W := KernelTools.summable_weight_inv (D + 1)
  have haB (R : ℕ) (j : PhaseMode (D + 1)) : ‖a R j‖ ≤ (K * C) * W j := by
    exact ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hbB j) (hbound R j) (norm_nonneg _) ((norm_nonneg _).trans (hbB j))))).trans_eq (by dsimp [W]; ring)
  have hTrace := RationalLayer.slice_smooth hv.1.1 hv.1.2.1 (le_refl (0 : ℝ))
  have hp : HasSum a₀ (average fun θ => inner ℝ (b θ) (v (θ, 0))) := by
    have h := moving_parseval_pair (u := fun z : Point (D + 1) × ℝ => b z.1) (q := v) ν 0 hb hTrace
    simpa only [a₀, u, phaseMoving, zero_smul, add_zero] using h
  have hsum := tendsto_tsum_of_dominated_convergence (hW.mul_left (K * C)) hlim
    (Eventually.of_forall haB)
  rw [hp.tsum_eq] at hsum
  refine hsum.congr fun R => ?_
  let J := nonzeroModes (D + 1) R
  have hz (j : PhaseMode (D + 1)) (hj : j ∉ J) : a R j = 0 := by
    simp only [a, uR, J, Ball.extend_apply, dite_eq_right hj, inner_zero_right, Complex.zero_re]
  change (∑' j, a R j) = _
  rw [tsum_eq_sum hz, PiLp.inner_apply, Complex.re_sum, ← J.sum_coe_sort (a R)]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [a, uR, J, Ball.extend_apply, dite_eq_left j.2]
    rfl

end BoundaryLayers.ConeGreenNeumann
