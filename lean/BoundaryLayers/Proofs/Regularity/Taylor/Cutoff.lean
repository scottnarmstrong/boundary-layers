/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.KernelExpansion.ConeTerm
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives

/-! A rescaled tangential cutoff. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.Taylor

open KernelExpansion

variable {D : ℕ}

@[expose] public def unitTip (D : ℕ) : ContDiffBump (0 : Point D) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

@[expose] public def tip (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (ε : ℝ)
    (n : Point (D + 1)) : ℝ :=
  unitTip D (ε⁻¹ • tang e n)

public theorem tip_nonneg (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (ε : ℝ) (n : Point (D + 1)) :
    0 ≤ tip e ε n := (unitTip D).nonneg

public theorem tip_le_one (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (ε : ℝ) (n : Point (D + 1)) :
    tip e ε n ≤ 1 := (unitTip D).le_one

public theorem tip_one {e : Point D →ₗᵢ[ℝ] Point (D + 1)} {ε : ℝ} (hε : 0 < ε)
    {n : Point (D + 1)} (hn : ‖tang e n‖ ≤ ε) : tip e ε n = 1 := by
  apply (unitTip D).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  change ε⁻¹ * ‖tang e n‖ ≤ 1
  exact (inv_mul_le_iff₀ hε).mpr (by simpa using hn)

public theorem tip_zero {e : Point D →ₗᵢ[ℝ] Point (D + 1)} {ε : ℝ} (hε : 0 < ε)
    {n : Point (D + 1)} (hn : 2 * ε ≤ ‖tang e n‖) : tip e ε n = 0 := by
  apply (unitTip D).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  change 2 ≤ ε⁻¹ * ‖tang e n‖
  exact (le_inv_mul_iff₀ hε).mpr (by simpa [mul_comm] using hn)

public theorem tip_smooth (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (ε : ℝ) :
    ContDiff ℝ ∞ (fun z : Point (D + 1) × Point (D + 1) => tip e ε z.1) := by
  let L : Point (D + 1) × Point (D + 1) →L[ℝ] Point D :=
    ε⁻¹ • (tang e).comp (ContinuousLinearMap.fst ℝ _ _)
  change ContDiff ℝ ∞ ((unitTip D) ∘ L)
  exact (unitTip D).contDiff.comp L.contDiff

public theorem tip_cut_bound (D j : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ (e : Point D →ₗᵢ[ℝ] Point (D + 1)) (ε : ℝ), 0 < ε →
      ∀ z : Point (D + 1) × Point (D + 1),
        ‖iteratedFDeriv ℝ j (fun x : Point (D + 1) × Point (D + 1) => 1 - tip e ε x.1) z‖ ≤
          M * ε⁻¹ ^ j := by
  let φ := unitTip D
  have hφ : HasCompactSupport (φ : Point D → ℝ) := φ.hasCompactSupport
  obtain ⟨M, hM, hb⟩ := hφ.exists_bound_iteratedFDeriv φ.contDiff j
  refine ⟨max 1 M, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro e ε hε z
  let L : Point (D + 1) × Point (D + 1) →L[ℝ] Point D :=
    ε⁻¹ • (tang e).comp (ContinuousLinearMap.fst ℝ _ _)
  have hL : ‖L‖ ≤ ε⁻¹ := by
    unfold L
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    refine mul_le_of_le_one_right (inv_nonneg.mpr hε.le) ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_tang e) (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1))
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr (tip_le_one e ε z.1))]
    exact (sub_le_self _ (tip_nonneg e ε z.1)).trans (le_max_left _ _)
  | succ j =>
    have hh := tip_smooth e ε
    have hj : (j + 1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j + 1 : ℕ∞) ≤ ⊤)
    rw [fun_iteratedFDeriv_sub_apply contDiffAt_const (hh.contDiffAt.of_le hj), iteratedFDeriv_succ_const]
    change ‖0 - iteratedFDeriv ℝ (j + 1) (φ ∘ L) z‖ ≤ _
    rw [zero_sub, norm_neg]
    refine (Cone.norm_comp_linear L isOpen_univ φ.contDiff.contDiffOn (mem_univ _) _).trans ?_
    exact mul_le_mul (le_trans (hb (j + 1) le_rfl (L z)) (le_max_right _ _))
      (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (le_trans zero_le_one (le_max_left _ _))

end BoundaryLayers.Taylor
