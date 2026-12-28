/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.CapGeometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Fintype.Pi

import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! Primitive poles and radial normalization for the series of cones. -/

open Set Metric
open scoped ContDiff

namespace BoundaryLayers.Series

/-- The height normalization is injective on primitive vectors. -/
public theorem primitive_direction_injective {d : ℕ} {j k : Fin d → ℤ}
    (hj : PrimitiveVector j) (hk : PrimitiveVector k) (h : direction j = direction k) : j = k := by
  let a := ‖lattice j‖
  let b := ‖lattice k‖
  have ha : 0 < a := norm_pos_iff.mpr (Interpolation.lattice_ne_zero hj.1)
  have hb : 0 < b := norm_pos_iff.mpr (Interpolation.lattice_ne_zero hk.1)
  have hab (i : Fin d) : b * (j i : ℝ) = a * (k i : ℝ) := by
    have hi := congrArg (fun v : Point d => v i) h
    change a⁻¹ * (j i : ℝ) = b⁻¹ * (k i : ℝ) at hi
    field_simp [ha.ne', hb.ne'] at hi
    linarith
  have hex : ∃ i, j i ≠ 0 := by
    by_contra! he
    exact hj.1 (funext he)
  obtain ⟨i, hi⟩ := hex
  have hcross (l : Fin d) : k i * j l = j i * k l := by
    have h₁ := congrArg ((k i : ℝ) * ·) (hab l)
    have h₂ := congrArg ((k l : ℝ) * ·) (hab i)
    have h₃ : b * ((k i : ℝ) * j l - (j i : ℝ) * k l) = 0 := by linear_combination h₁ - h₂
    have h₄ := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left hb.ne')
    exact_mod_cast h₄
  have hg := congrArg (Finset.univ.gcd : (Fin d → ℤ) → ℤ) (funext hcross)
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hj.2, hk.2, mul_one, mul_one,
    ← Int.abs_eq_normalize, ← Int.abs_eq_normalize] at hg
  have hgr : |(k i : ℝ)| = |(j i : ℝ)| := by exact_mod_cast hg
  have habs := congrArg abs (hab i)
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, hgr] at habs
  have hi' : |(j i : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hi)
  have hba := mul_right_cancel₀ hi' habs
  funext l
  have hl := hab l
  rw [hba] at hl
  exact_mod_cast (mul_left_cancel₀ ha.ne' hl)

/-- Distinct primitive poles of height at most K have separation at least K to the power minus two. -/
public theorem primitive_separation {d : ℕ} {j k : Fin d → ℤ} {K : ℝ}
    (hj : PrimitiveVector j) (hk : PrimitiveVector k) (hne : j ≠ k)
    (hjK : ‖lattice j‖ ≤ K) (hkK : ‖lattice k‖ ≤ K) :
    (K ^ 2)⁻¹ ≤ ‖direction j - direction k‖ := by
  have hp : 0 < ‖lattice j‖ * ‖lattice k‖ := mul_pos
    (norm_pos_iff.mpr (Interpolation.lattice_ne_zero hj.1))
    (norm_pos_iff.mpr (Interpolation.lattice_ne_zero hk.1))
  have hK : 0 < K := (norm_pos_iff.mpr (Interpolation.lattice_ne_zero hj.1)).trans_le hjK
  have hsep : direction j = direction k ∨
      (‖lattice j‖ * ‖lattice k‖)⁻¹ ≤ ‖direction j - direction k‖ :=
    (RegLatticeSeparation.proof d j k hj.1 hk.1).1
  refine le_trans ?_ (hsep.resolve_left (fun h => hne (primitive_direction_injective hj hk h)))
  rw [inv_le_inv₀ (pow_pos hK _) hp, pow_two]
  gcongr

/-- A ball about a unit point moves its normalized direction by at most twice the radius. -/
public theorem norm_normalized_sub_le {d : ℕ} {n x : Point d} (hn : ‖n‖ = 1)
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x - n‖ ≤ 2 * ‖x - n‖ := by
  have hform : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul, one_smul]
  have hnorm : ‖‖x‖⁻¹ • x - x‖ = |1 - ‖x‖| := by
    rw [hform, norm_smul, Real.norm_eq_abs]
    calc
      _ = |(‖x‖⁻¹ - 1) * ‖x‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      _ = _ := congrArg abs (by rw [sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])
  have hdist := abs_norm_sub_norm_le n x
  rw [hn, norm_sub_rev] at hdist
  have h := norm_sub_le_norm_sub_add_norm_sub (‖x‖⁻¹ • x) x n
  rw [hnorm] at h
  linarith

/-- There are finitely many primitive directions of bounded height. -/
public theorem finite_poles (d : ℕ) (K : ℝ) :
    {k : Fin d → ℤ | PrimitiveVector k ∧ ‖lattice k‖ ≤ K}.Finite := by
  let I : Set ℤ := Icc (-⌈K⌉) ⌈K⌉
  refine (Set.Finite.pi' (fun _ : Fin d => finite_Icc (-⌈K⌉) ⌈K⌉)).subset ?_
  intro k hk i
  have hi : |(k i : ℝ)| ≤ (⌈K⌉ : ℝ) := by
    have h := (PiLp.norm_apply_le (lattice k) i).trans (hk.2.trans (Int.le_ceil K))
    simpa [lattice, vec, Real.norm_eq_abs] using h
  exact ⟨by exact_mod_cast (abs_le.mp hi).1, by exact_mod_cast (abs_le.mp hi).2⟩

/-- The shell is open. -/
public theorem isOpen_shell (d : ℕ) : IsOpen (shell d) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Radial normalization is smooth on the shell. -/
public theorem normalize_contDiffOn_shell (d : ℕ) :
    ContDiffOn ℝ ∞ (fun x : Point d => ‖x‖⁻¹ • x) (shell d) := by
  intro x hx
  have hp : 0 < ‖x‖ := by have := hx.1; linarith
  exact (((contDiffAt_norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul contDiffAt_id).contDiffWithinAt

end BoundaryLayers.Series
