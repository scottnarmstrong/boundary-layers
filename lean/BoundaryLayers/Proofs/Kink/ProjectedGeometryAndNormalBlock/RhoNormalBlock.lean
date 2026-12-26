/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.LayerBounds
public import BoundaryLayers.Statements.Kink.Reduction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace BoundaryLayers

open scoped BigOperators

/-- SZ16 L791–798. The projected coordinate has the
stated squared length and is positive at Diophantine normals. -/
public theorem KinkRho.proof : KinkRho.Stmt := by
  intro d i n hn
  have he : ‖basis i‖ = 1 := by simp [basis]
  have hi : inner ℝ n (basis i) = n i := by
    simp [basis, EuclideanSpace.inner_single_right]
  have hs : Kink.rho i n ^ 2 = 1 - n i ^ 2 := by
    rw [Kink.rho, project, norm_sub_sq_real, norm_smul, hn, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm n (basis i),
      he, hi]
    ring
  have hsum : (∑ k, (n k) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  refine ⟨hs, ?_, ?_⟩
  · intro j hj
    have hle : (n j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, (n k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (n k))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hadd := Finset.sum_erase_add (s := Finset.univ) (f := fun k => (n k) ^ 2)
      (Finset.mem_univ i)
    rw [hsum] at hadd
    linarith
  · rintro ⟨_, κ, hκ, hbound⟩
    let z : Fin d → ℤ := fun k => if k = i then 1 else 0
    have hz : z ≠ 0 := by
      intro h
      have hh := congrFun h i
      simp [z] at hh
    have hzreal : lattice z = basis i := by
      ext k
      by_cases hk : k = i
      · subst k
        simp [lattice, vec, z, basis]
      · simp [lattice, vec, z, basis, hk]
    have hb := hbound z hz
    rw [hzreal, he, Real.one_rpow, mul_one] at hb
    exact hκ.trans_le hb


/-- AKMP L1030–1032. The laminate's effective normal
block is scalar, with uniform bounds and an explicit inverse. -/
public theorem KinkNormalBlock.proof : KinkNormalBlock.Stmt := by
  intro d i f h χ H hp hc n hn
  dsimp only
  have hrho := (KinkRho.proof i n hn).1
  have hsum : (∑ k, (n k) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have hentry : normalBlock H n 0 0 = h * (n i) ^ 2 + Kink.rho i n ^ 2 := by
    change (∑ k, ∑ l, n k * H k l 0 0 * n l) = _
    have hdiag (k : Fin d) :
        (∑ l, n k * H k l 0 0 * n l) = (if k = i then h else 1) * (n k) ^ 2 := by
      rw [Finset.sum_eq_single k]
      · rw [hc.2 k k]
        simp
        ring
      · intro l _ hl
        simp [hc.2 k l, Ne.symm hl]
      · simp
    simp_rw [hdiag]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hrest : (∑ k ∈ Finset.univ.erase i, (if k = i then h else 1) * (n k) ^ 2) =
        ∑ k ∈ Finset.univ.erase i, (n k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [Finset.ne_of_mem_erase hk]
    rw [hrest, hrho]
    simp only [ite_true, eq_self]
    have hadd := Finset.sum_erase_add (s := Finset.univ) (f := fun k => (n k) ^ 2)
      (Finset.mem_univ i)
    rw [hsum] at hadd
    linarith
  have hlo : 49 / 50 ≤ h * (n i) ^ 2 + Kink.rho i n ^ 2 := by
    rw [hrho]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2.2.2.1) (sq_nonneg (n i)),
      sq_nonneg (Kink.rho i n)]
  have hhi : h * (n i) ^ 2 + Kink.rho i n ^ 2 ≤ 51 / 50 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2.2.2.2.1) (sq_nonneg (n i)),
      sq_nonneg (Kink.rho i n)]
  refine ⟨hentry, ?_, hlo, hhi⟩
  rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Ring.inverse_eq_inv, hentry]

end BoundaryLayers
