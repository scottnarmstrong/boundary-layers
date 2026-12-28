/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Weighted
import all BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts

/-! Weighted control of the finite layer flux. -/

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallLimit

public theorem weighted_flux (d : ℕ) (σ : ℤ) : ∃ r : ℕ,
    ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (T : Finset (PhaseMode d)) (e q : ModeArray T (PhaseGrad d m)),
        q = coeffB L T e →
        (∑ k : T, (phaseWeight 1 σ k.1) ^ 2 * ‖q k‖ ^ 2) ≤
          C * (∑ k : T, (phaseWeight 1 σ k.1) ^ 2 * ‖e k‖ ^ 2) := by
  obtain ⟨r, hr⟩ := PhaseWeightedOperator.proof d σ
  refine ⟨r, fun m ell M hell hM => ?_⟩
  obtain ⟨K, hK, ε, hε, hε1, hop⟩ := hr m ell M hell hM
  obtain ⟨_, -, hw⟩ := PhaseWeightFacts.proof d
  obtain ⟨B, hB, hw⟩ := hw σ ε hε hε1
  have hB0 := zero_lt_one.trans_le hB
  refine ⟨B ^ 4 * K ^ 2, by positivity, ?_⟩
  intro A L hA he hb hKL T e q hq
  obtain ⟨Ls, hac, hrep⟩ := hop A he hA hb ε hε le_rfl
  let E := WithLp.toLp 2 fun j : T => phaseWeight ε σ j.1 • e j
  let Q := WithLp.toLp 2 fun j : T => phaseWeight ε σ j.1 • q j
  have hQE : Q = coeffB Ls T E := by
    apply PiLp.ext
    intro j
    change phaseWeight ε σ j.1 • q j = coeffB Ls T E j
    rw [hq, coeffB_apply, coeffB_apply]
    exact (weighted_coeff hKL hrep hε T e j.1).symm
  have hN (g : ModeArray T (PhaseGrad d m)) :
      ‖(WithLp.toLp 2 (fun k : T => phaseWeight ε σ k.1 • g k) : ModeArray T (PhaseGrad d m))‖ ^ 2 =
        ∑ k : T, (phaseWeight ε σ k.1) ^ 2 * ‖g k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ‖phaseWeight ε σ k.1 • g k‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (hw k.1).1.le, mul_pow]
  have hLQ : (∑ k : T, (phaseWeight 1 σ k.1) ^ 2 * ‖q k‖ ^ 2) ≤ B ^ 2 * ‖Q‖ ^ 2 := by
    rw [hN q, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc, ← mul_pow]
    have hp : 0 ≤ phaseWeight 1 σ k.1 := zpow_nonneg (by positivity) _
    simpa only [mul_pow, mul_assoc] using
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (hw k.1).2.2 2) (sq_nonneg ‖q k‖))
  have hLE : ‖E‖ ^ 2 ≤ B ^ 2 * ∑ k : T, (phaseWeight 1 σ k.1) ^ 2 * ‖e k‖ ^ 2 := by
    rw [hN e, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc, ← mul_pow]
    simpa only [mul_pow, mul_assoc] using
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw k.1).1.le (hw k.1).2.1 2) (sq_nonneg ‖e k‖))
  have hnorm : ‖Q‖ ^ 2 ≤ K ^ 2 * ‖E‖ ^ 2 := by
    rw [hQE, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (coeffB_norm hac.1 T E) 2
  refine hLQ.trans ((mul_le_mul_of_nonneg_left (hnorm.trans
    (mul_le_mul_of_nonneg_left hLE (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_)
  ring

end BoundaryLayers.RationalLimit
