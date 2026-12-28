/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract

/-! Separation of rational directions: the Gram determinant of two integer vectors is a nonnegative integer, so it
vanishes or is at least one. -/

open scoped RealInnerProductSpace

namespace BoundaryLayers

namespace Interpolation

private theorem inner_lattice {d : ℕ} (j k : Fin d → ℤ) :
    ⟪lattice j, lattice k⟫ = ((∑ i, j i * k i : ℤ) : ℝ) := by
  simp [lattice, vec, PiLp.inner_apply, mul_comm]

private theorem lattice_ne_zero {d : ℕ} {j : Fin d → ℤ} (hj : j ≠ 0) : lattice j ≠ 0 := by
  intro h
  apply hj
  funext i
  have h' := congrArg (fun v : Point d => v i) h
  simpa [lattice, vec] using h'

private theorem one_le_norm_lattice {d : ℕ} {j : Fin d → ℤ} (hj : j ≠ 0) : 1 ≤ ‖lattice j‖ := by
  have h0 : 0 < ‖lattice j‖ := norm_pos_iff.2 (lattice_ne_zero hj)
  have h1 : ‖lattice j‖ ^ 2 = ((∑ i, j i * j i : ℤ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_lattice]
  have h2 : (0 : ℝ) < ((∑ i, j i * j i : ℤ) : ℝ) := h1 ▸ pow_pos h0 2
  have h3 : (0 : ℤ) < ∑ i, j i * j i := by exact_mod_cast h2
  have h4 : (1 : ℝ) ≤ ((∑ i, j i * j i : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ ∑ i, j i * j i by omega)
  rw [← h1] at h4
  exact (one_le_sq_iff₀ h0.le).1 h4

/-- The Gram determinant of two integer vectors is zero or at least one. -/
private theorem gram {d : ℕ} (j k : Fin d → ℤ) :
    ‖lattice j‖ ^ 2 * ‖lattice k‖ ^ 2 - ⟪lattice j, lattice k⟫ ^ 2 = 0 ∨
      1 ≤ ‖lattice j‖ ^ 2 * ‖lattice k‖ ^ 2 - ⟪lattice j, lattice k⟫ ^ 2 := by
  have hcs : 0 ≤ ‖lattice j‖ ^ 2 * ‖lattice k‖ ^ 2 - ⟪lattice j, lattice k⟫ ^ 2 := by
    have h := abs_real_inner_le_norm (lattice j) (lattice k)
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at h'
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ,
      ‖lattice j‖ ^ 2 * ‖lattice k‖ ^ 2 - ⟪lattice j, lattice k⟫ ^ 2 = (n : ℝ) := by
    refine ⟨(∑ i, j i * j i) * (∑ i, k i * k i) - (∑ i, j i * k i) ^ 2, ?_⟩
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_lattice, inner_lattice,
      inner_lattice]
    push_cast
    ring
  rw [hn] at hcs ⊢
  have h0 : 0 ≤ n := by exact_mod_cast hcs
  rcases h0.eq_or_lt with h | h
  · left
    exact_mod_cast h.symm
  · right
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)

end Interpolation

open Interpolation in
/-- Separation of two rational directions. -/
public theorem RegLatticeSeparation.proof : RegLatticeSeparation.Stmt := by
  intro d j k hj hk
  dsimp only
  set a := ‖lattice j‖ with ha
  set b := ‖lattice k‖ with hb
  set ν := a⁻¹ • lattice j with hν
  set μ := b⁻¹ • lattice k with hμ
  have ha1 : 1 ≤ a := one_le_norm_lattice hj
  have hb1 : 1 ≤ b := one_le_norm_lattice hk
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb1
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0.ne']
  have hμ1 : ‖μ‖ = 1 := by
    rw [hμ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne']
  set c := ⟪ν, μ⟫ with hc
  have hkμ : lattice k = b • μ := by
    rw [hμ, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul]
  have hcab : c * (a * b) = ⟪lattice j, lattice k⟫ := by
    rw [hc, hν, hμ, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hG : a ^ 2 * b ^ 2 - ⟪lattice j, lattice k⟫ ^ 2 = (a * b) ^ 2 * (1 - c ^ 2) := by
    rw [← hcab]
    ring
  have hdist : ‖ν - μ‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hν1, hμ1, ← hc]
    ring
  have hproj : project ν (lattice k) = b • (μ - c • ν) := by
    have h : ⟪ν, lattice k⟫ = b * c := by rw [hkμ, real_inner_smul_right]
    rw [project, h, smul_sub, ← hkμ, ← smul_smul b c ν]
  have hperp : ‖μ - c • ν‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, hμ1, real_inner_smul_right, real_inner_comm, ← hc, norm_smul, hν1,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hcases : 1 - c ^ 2 = 0 ∨ (a ^ 2)⁻¹ * (b ^ 2)⁻¹ ≤ 1 - c ^ 2 := by
    have hab : 0 < (a * b) ^ 2 := by positivity
    rcases gram j k with h | h
    · rw [← ha, ← hb, hG] at h
      left
      exact (mul_eq_zero.1 h).resolve_left hab.ne'
    · rw [← ha, ← hb, hG] at h
      right
      rw [← mul_inv, ← mul_pow, inv_eq_one_div, div_le_iff₀ hab]
      linarith
  have hzero : 1 - c ^ 2 = 0 → μ = ν ∨ μ = -ν := by
    intro h
    have h0 : ‖μ - c • ν‖ = 0 := by
      rw [← sq_eq_zero_iff, hperp, h]
    have h1 : μ = c • ν := sub_eq_zero.1 (norm_eq_zero.1 h0)
    have h2 : c ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.1 h2 with h3 | h3
    · left
      rw [h1, h3, one_smul]
    · right
      rw [h1, h3, neg_one_smul]
  have hnp : ‖project ν (lattice k)‖ ^ 2 = b ^ 2 * (1 - c ^ 2) := by
    rw [hproj, norm_smul, mul_pow, hperp, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_⟩
  · rcases hcases with h | h
    · rcases hzero h with h' | h'
      · exact Or.inl h'.symm
      · right
        have h2 : ‖ν - μ‖ = 2 := by
          rw [h', sub_neg_eq_add, ← two_smul ℝ ν, norm_smul, hν1]
          norm_num
        rw [h2]
        have : (a * b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ha1 hb1)
        linarith
    · right
      have hc1 : c ≤ 1 := by
        have := real_inner_le_norm ν μ
        rwa [hν1, hμ1, mul_one, ← hc] at this
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
      rw [hdist, inv_pow, mul_pow, mul_inv]
      refine h.trans ?_
      nlinarith [sq_nonneg (1 - c)]
  · rcases hcases with h | h
    · left
      rw [← norm_eq_zero, ← sq_eq_zero_iff, hnp, h, mul_zero]
    · right
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
      rw [hnp, inv_pow]
      calc (a ^ 2)⁻¹ = b ^ 2 * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) := by field_simp
        _ ≤ b ^ 2 * (1 - c ^ 2) := by gcongr
  · intro h
    apply hzero
    rw [h, norm_zero, zero_pow two_ne_zero] at hnp
    exact (mul_eq_zero.1 hnp.symm).resolve_left (pow_ne_zero 2 hb0.ne')

end BoundaryLayers
