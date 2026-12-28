/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import all BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts
import BoundaryLayers.Proofs.Regularity.RationalLimit.Depth

/-! Coercivity and energy bounds with the weights. -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallLimit

variable {d m : ℕ} {n : Point d} {R : ℕ}
variable {v h w : PhaseMode d → ℝ → PhaseVec (Fin m)}
variable {e q : PhaseMode d → ℝ → PhaseGrad d m}

public theorem modal_coercivity (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (T : Finset (PhaseMode d)) {ell M : ℝ} (hL : PhaseAccretive ell M L)
    (hrep : ∀ t, ∀ k ∈ T,
      q k t = L (arrayExtend T _ (WithLp.toLp 2 fun j : T => e j.1 t)) k) (t : ℝ) :
    (∑ k ∈ T, ‖q k t‖ ^ 2) ≤ M ^ 2 * ∑ k ∈ T, ‖e k t‖ ^ 2 ∧
      ell * (∑ k ∈ T, ‖e k t‖ ^ 2) ≤ ∑ k ∈ T, (inner ℂ (e k t) (q k t)).re := by
  let E := WithLp.toLp 2 fun j : T => e j.1 t
  let Q := WithLp.toLp 2 fun j : T => q j.1 t
  have hQ : Q = coeffB L T E := PiLp.ext fun j => (hrep t j.1 j.2).trans
    (coeffB_apply L T E j).symm
  have hE : ‖E‖ ^ 2 = ∑ k ∈ T, ‖e k t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_coe_sort T (fun k => ‖e k t‖ ^ 2)
  have hq : ‖Q‖ ^ 2 = ∑ k ∈ T, ‖q k t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_coe_sort T (fun k => ‖q k t‖ ^ 2)
  have hinner : (inner ℂ E Q).re = ∑ k ∈ T, (inner ℂ (e k t) (q k t)).re := by
    rw [PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_coe_sort T (fun k => (inner ℂ (e k t) (q k t)).re)
  refine ⟨?_, ?_⟩
  · rw [← hq, ← hE, hQ, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (coeffB_norm hL.1 T E) 2
  · rw [← hinner, ← hE, hQ]
    exact coeffB_accretive hL.2 T E

/-- Weighted energy beyond depth \(s\), with a rate independent of the cutoff. -/
public theorem weighted_depth (d : ℕ) (σ : ℤ) : ∃ r : ℕ,
    ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M →
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R : ℕ) (γ : ℝ), ‖n‖ = 1 → 0 < γ →
        (∀ k ∈ modeBall d R, freq n k ≠ 0 → γ ≤ ‖freq n k‖) →
        ∀ (v h w : PhaseMode d → ℝ → PhaseVec (Fin m)) (e q : PhaseMode d → ℝ → PhaseGrad d m),
          Modal n (modeBall d R) v h w e q →
          (∀ t, ∀ k ∈ modeBall d R,
            q k t = L (arrayExtend (modeBall d R) _ (WithLp.toLp 2 fun j => e j.1 t)) k) →
          ∀ s ≥ 0, (∫ t in Ioi s, ∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 * ‖e k t‖ ^ 2) ≤
            C * Real.exp (-(κ * γ * s)) * ∑ k ∈ modeBall d R, (phaseWeight 1 σ k) ^ 2 *
              (‖freq n k‖ * ‖v k 0‖ ^ 2 + ‖h k 0‖ ^ 2 / ‖freq n k‖) := by
  obtain ⟨r, hr⟩ := PhaseWeightedOperator.proof d σ
  refine ⟨r, fun m ell M hell hM => ?_⟩
  obtain ⟨K, hK, ε, hε, hε1, hop⟩ := hr m ell M hell hM
  obtain ⟨_, -, hw⟩ := PhaseWeightFacts.proof d
  obtain ⟨B, hB, hw⟩ := hw σ ε hε hε1
  have hB0 := zero_lt_one.trans_le hB
  have hell2 : 0 < ell / 2 := by positivity
  refine ⟨B ^ 4 / (ell / 2), 2 * (ell / 2) / (1 + K ^ 2), by positivity, by positivity, ?_⟩
  intro A L hA he hb hKL n R γ hn hγ hgap v h w e q hm hq s hs
  obtain ⟨Ls, hac, hrep⟩ := hop A he hA hb ε hε le_rfl
  let T := modeBall d R
  let c := fun k : PhaseMode d => phaseWeight ε σ k
  let es := fun k t => c k • e k t
  let qs := fun k t => c k • q k t
  have hq' (t : ℝ) (k : PhaseMode d) (hk : k ∈ T) :
      qs k t = Ls (arrayExtend T _ (WithLp.toLp 2 fun j : T => es j.1 t)) k := by
    rw [show qs k t = c k • q k t from rfl, hq t k hk]
    exact weighted_coeff hKL hrep hε T (WithLp.toLp 2 fun j : T => e j.1 t) k |>.symm
  have hc (t : ℝ) := modal_coercivity Ls T hac hq' t
  have hJ := energy_depth hn (hm.weight c) hγ hell2 hgap
    (fun t _ => (hc t).1) (fun t _ => (hc t).2) s hs
  let F := fun t => ∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 * ‖e k t‖ ^ 2
  let Fs := fun t => ∑ k ∈ T, ‖es k t‖ ^ 2
  let W := ∑ k ∈ T, (phaseWeight 1 σ k) ^ 2 *
    (‖freq n k‖ * ‖v k 0‖ ^ 2 + ‖h k 0‖ ^ 2 / ‖freq n k‖)
  let J := ∑ k ∈ T, (inner ℂ (c k • v k 0) (c k • h k 0)).re
  let r := 2 * γ * (ell / 2) / (1 + K ^ 2)
  change (ell / 2) * (∫ t in Ioi s, Fs t) ≤ Real.exp (-(r * s)) * J at hJ
  have hF (t : ℝ) : F t ≤ B ^ 2 * Fs t := by
    dsimp [F, Fs]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (hw k).1.le, mul_pow, ← mul_assoc, ← mul_pow]
    have hpos : 0 ≤ phaseWeight 1 σ k := zpow_nonneg (by positivity) _
    simpa only [mul_pow, mul_assoc] using
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos (hw k).2.2 2) (sq_nonneg ‖e k t‖))
  have hJW : J ≤ B ^ 2 * W := by
    dsimp [J, W]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hinner : (inner ℂ (c k • v k 0) (c k • h k 0)).re =
        c k ^ 2 * (inner ℂ (v k 0) (h k 0)).re := by
      change (inner ℂ ((c k : ℂ) • v k 0) ((c k : ℂ) • h k 0)).re = _
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      simp [Complex.mul_re, pow_two, mul_assoc]
    rw [hinner]
    have hp (p : ℝ) (hp : 0 < p) :
        (inner ℂ (v k 0) (h k 0)).re ≤ p * ‖v k 0‖ ^ 2 + ‖h k 0‖ ^ 2 / p := by
      have hi := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (v k 0) (h k 0))
      have hsq := sq_nonneg (p * ‖v k 0‖ - ‖h k 0‖)
      rw [← mul_div_cancel_right₀ (p * ‖v k 0‖ ^ 2) hp.ne', ← add_div]
      apply (le_div_iff₀ hp).mpr
      nlinarith only [hsq, mul_le_mul_of_nonneg_right hi hp.le, mul_nonneg
        (mul_nonneg hp.le (norm_nonneg (v k 0))) (norm_nonneg (h k 0)), sq_nonneg ‖h k 0‖]
    by_cases hk0 : freq n k = 0
    · rw [(hm.zero k hk hk0 0).1, inner_zero_left, Complex.zero_re, mul_zero]
      positivity
    · have hcoef := pow_le_pow_left₀ (hw k).1.le (hw k).2.1 2
      rw [mul_pow] at hcoef
      have hle := mul_le_mul_of_nonneg_left (hp _ (norm_pos_iff.mpr hk0)) (sq_nonneg (c k))
      refine hle.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  obtain ⟨D, a, ha, hdec⟩ := hm.decay
  have heI (k : PhaseMode d) (hk : k ∈ T) := sq_integrable (hm.cont_e k hk) ha
    (fun t ht => (hdec k hk t ht).2.2.1)
  have hFi : IntegrableOn F (Ioi s) := by
    apply IntegrableOn.mono_set _ (Ioi_subset_Ioi hs)
    exact integrable_finsetSum T (fun k hk => (heI k hk).const_mul _)
  have hFsi : IntegrableOn Fs (Ioi s) := by
    have key (k : PhaseMode d) (t : ℝ) : ‖es k t‖ ^ 2 = (c k) ^ 2 * ‖e k t‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hw k).1.le, mul_pow]
    simp only [Fs, key]
    apply IntegrableOn.mono_set _ (Ioi_subset_Ioi hs)
    exact integrable_finsetSum T (fun k hk => (heI k hk).const_mul _)
  have hi := setIntegral_mono_on hFi (hFsi.const_mul (B ^ 2)) measurableSet_Ioi (fun t _ => hF t)
  rw [integral_const_mul] at hi
  have heB := hJ.trans (mul_le_mul_of_nonneg_left hJW (Real.exp_pos _).le)
  have hr : r * s = 2 * (ell / 2) / (1 + K ^ 2) * γ * s := by dsimp [r]; ring
  rw [← hr]
  calc
    _ ≤ B ^ 2 * (∫ t in Ioi s, Fs t) := hi
    _ ≤ B ^ 2 * ((Real.exp (-(r * s)) * (B ^ 2 * W)) / (ell / 2)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hell2).mpr (by simpa only [mul_comm] using heB))
        (sq_nonneg _)
    _ = _ := by ring

end BoundaryLayers.RationalLimit
