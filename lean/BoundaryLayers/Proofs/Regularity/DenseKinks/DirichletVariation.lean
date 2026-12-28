/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.EnergySeries
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.SlowBlock.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval

/-! The summation in the Dirichlet first variation. -/

open scoped ENNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- The positive Fourier sum over nonzero parallel frequencies in the first variation. -/
@[expose] public def variationSum (a : Point d → ℝ) (k : PhaseMode d) : ℝ :=
  ∑' c : ℤ, ‖phaseFreq (c • k)‖ * ‖cellCoeff (fun y => (a y : ℂ)) (c • k)‖ ^ 2

private theorem variationSummable {a : Point d → ℝ} (ha : TorusSmooth a)
    {k : PhaseMode d} (hk : k ≠ 0) :
    Summable fun c : ℤ => ‖phaseFreq (c • k)‖ * ‖cellCoeff (fun y => (a y : ℂ)) (c • k)‖ ^ 2 := by
  let A : Field d 1 := fun x => vec fun _ => a x
  have hA : TorusSmooth A := by
    refine ⟨(contDiff_piLp 2).2 (fun i => ?_), fun y z => ?_⟩
    · exact ha.1
    · exact congrArg (fun r : ℝ => vec fun _ : Fin 1 => r) (ha.2 y z)
  obtain ⟨x, hx, _⟩ := (PhaseSpectrumParseval.proof A hA).2.2 1 1 one_pos
  have hsq : Summable (fun j : PhaseMode d => ‖x j‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hsub := (hsq.comp_injective (RegSlowBlock.smul_mode_injective hk)).mul_left (2 * Real.pi)
  refine hsub.of_nonneg_of_le (fun c => by positivity) (fun c => ?_)
  dsimp only [Function.comp_apply]
  have hz (j : PhaseMode d) : ‖phaseSlice A j‖ = ‖cellCoeff (fun y => (a y : ℂ)) j‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one]
    change √(‖cellCoeff (fun y => (a y : ℂ)) j‖ ^ 2) = _
    exact Real.sqrt_sq (norm_nonneg _)
  rw [Ball.phaseFreq_norm, hx, norm_smul, Real.norm_of_nonneg (by
    simp only [phaseWeight, zpow_one, one_mul]
    positivity), hz, mul_assoc]
  simp only [phaseWeight, zpow_one, one_mul]
  gcongr
  rw [mul_pow]
  gcongr
  nlinarith [norm_nonneg (lattice (c • k)), sq_nonneg ‖lattice (c • k)‖]

public theorem variationSum_pos {a : Point d → ℝ} (ha : TorusSmooth a)
    {k : PhaseMode d} (hk : k ≠ 0)
    (haₖ : cellCoeff (fun y => (a y : ℂ)) k ≠ 0) :
    0 < variationSum a k := by
  unfold variationSum
  have hterm : 0 < ‖phaseFreq ((1 : ℤ) • k)‖ *
      ‖cellCoeff (fun y => (a y : ℂ)) ((1 : ℤ) • k)‖ ^ 2 := by
    rw [one_smul, Ball.phaseFreq_norm]
    have hk' := Ball.lattice_norm_ge hk
    have ha' := norm_pos_iff.mpr haₖ
    positivity
  exact hterm.trans_le ((variationSummable ha hk).le_tsum 1 (fun c _ => by positivity))

private theorem complex_mode_pair (r b : ℝ) (a : ℂ) (hr : r ≠ 0) :
    (inner ℂ (-Complex.I * ((r / r ^ 2 : ℝ) : ℂ) * a)
      (-Complex.I * ((r * b : ℝ) : ℂ) * a)).re = b * ‖a‖ ^ 2 := by
  rw [RCLike.inner_apply]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

public theorem dirichlet_variation_formula (a : Point d → ℝ) (u : Point d)
    {k : PhaseMode d} (hk : k ≠ 0) {X Y : PhaseMode d → PhaseVec (Fin 1)}
    (hX : ∀ c : ℤ, c ≠ 0 → X (c • k) 0 = -Complex.I *
      ((inner ℝ (direction k) (phaseFreq (c • k)) / ‖phaseFreq (c • k)‖ ^ 2 : ℝ) : ℂ) *
      cellCoeff (fun y => (a y : ℂ)) (c • k))
    (hY : ∀ c : ℤ, c ≠ 0 → Y (c • k) 0 = -Complex.I *
      (inner ℝ (phaseFreq (c • k)) u : ℂ) * cellCoeff (fun y => (a y : ℂ)) (c • k)) :
    weightedPair k X Y = inner ℝ (direction k) u * variationSum a k := by
  unfold weightedPair variationSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul, mul_zero]
  · let r : ℝ := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
    have hr : r ≠ 0 := by
      have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hk' : 0 < ‖lattice k‖ := zero_lt_one.trans_le (Ball.lattice_norm_ge hk)
      exact mul_ne_zero hc' (by positivity)
    have hn := RationalLimit.direction_norm hk
    have hf : phaseFreq (c • k) = r • direction k := by
      rw [BallSlope.slow_frequency c hk, smul_smul]
    have hα : inner ℝ (direction k) (phaseFreq (c • k)) = r := by
      rw [hf, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
      norm_num
    have hβ : inner ℝ (phaseFreq (c • k)) u = r * inner ℝ (direction k) u := by
      rw [hf, real_inner_smul_left]
    have hlen : ‖phaseFreq (c • k)‖ ^ 2 = r ^ 2 := by
      rw [hf, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    rw [PiLp.inner_apply, Fin.sum_univ_one, hX c hc, hY c hc, hα, hβ, hlen, complex_mode_pair _ _ _ hr]
    ring

end BoundaryLayers.DenseKinks
