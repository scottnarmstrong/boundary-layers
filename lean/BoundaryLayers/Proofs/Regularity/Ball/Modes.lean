/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Layer
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! Retained modes and rational directions. -/

open scoped RealInnerProductSpace

namespace BoundaryLayers.Ball

variable {d : ℕ}

public theorem lattice_norm_ge {k : PhaseMode d} (hk : k ≠ 0) : 1 ≤ ‖lattice k‖ :=
  Interpolation.one_le_norm_lattice hk

public theorem modeBall_mem {R : ℕ} {k : PhaseMode d} :
    k ∈ modeBall d R ↔ ‖lattice k‖ ≤ R := by
  refine ⟨mem_modeBall_norm, fun hk => Finset.mem_filter.mpr ⟨?_, hk⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  have h : ‖(lattice k) i‖ ≤ (R : ℝ) := (PiLp.norm_apply_le (lattice k) i).trans hk
  change ‖(k i : ℝ)‖ ≤ (R : ℝ) at h
  rw [Real.norm_eq_abs, abs_le] at h
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

public theorem modeBall_card_le (R : ℕ) (hR : 2 ≤ R) :
    (modeBall d R).card ≤ R ^ (3 * d) := by
  have hc : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) R).card :=
      Finset.card_filter_le _ _
    _ = (2 * R + 1) ^ d := by rw [Fintype.card_piFinset_const, hc]
    _ ≤ _ := by
      rw [pow_mul]
      gcongr
      have hs : 2 * R ≤ R ^ 2 := by nlinarith
      have ht : 2 * R ^ 2 ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul_left (R ^ 2) hR]
      omega

public theorem direction_unit {k : PhaseMode d} (hk : k ≠ 0) : ‖direction k‖ = 1 := by
  have h : 0 < ‖lattice k‖ := lt_of_lt_of_le zero_lt_one (lattice_norm_ge hk)
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

private theorem lattice_zero : lattice (0 : PhaseMode d) = 0 := by
  ext i
  simp [lattice, vec]

public theorem phaseFreq_zero : phaseFreq (0 : PhaseMode d) = 0 := by simp [phaseFreq, lattice_zero]

public theorem phaseFreq_sub (j k : PhaseMode d) : phaseFreq (j - k) = phaseFreq j - phaseFreq k := by
  rw [phaseFreq, phaseFreq, phaseFreq, ← smul_sub]
  congr 1
  ext i
  simp [lattice, vec, Int.cast_sub]

public theorem primitive_neg {k : PhaseMode d} (hk : PrimitiveVector k) :
    PrimitiveVector (-k) := by
  refine ⟨neg_ne_zero.mpr hk.1, ?_⟩
  change Finset.univ.gcd (fun i => -k i) = 1
  have h : (fun i => -k i) = fun i => (-1 : ℤ) * k i := by ext i; ring
  rw [h, Finset.gcd_mul_left, hk.2]
  decide

public theorem lattice_neg (k : PhaseMode d) : lattice (-k) = -lattice k := by
  ext i
  simp [lattice, vec]

public theorem direction_neg (k : PhaseMode d) : direction (-k) = -direction k := by
  rw [direction, lattice_neg, norm_neg, smul_neg, direction]

public theorem exists_primitive {k : PhaseMode d} (hk : k ≠ 0) :
    ∃ j : PhaseMode d, PrimitiveVector j ∧ direction j = direction k ∧ ‖lattice j‖ ≤ ‖lattice k‖ := by
  have hi : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj, hjg⟩ := Finset.extract_gcd k
    (show (Finset.univ : Finset (Fin d)).Nonempty from ⟨i, Finset.mem_univ _⟩)
  let g := Finset.univ.gcd k
  have hgn : normalize g = g := Finset.normalize_gcd
  have hg0 : g ≠ 0 := fun h => hi (Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ _))
  have hg : 1 ≤ g := by
    have h : 0 ≤ g := Int.nonneg_of_normalize_eq_self hgn
    omega
  have hj0 : j ≠ 0 := fun h => hi (by rw [hj i (Finset.mem_univ _), h]; simp)
  have hl : lattice k = (g : ℝ) • lattice j := by
    ext i
    simp only [lattice, vec, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hj i (Finset.mem_univ _), Int.cast_mul]
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hgn' : 0 < (g : ℝ) := lt_of_lt_of_le zero_lt_one hg'
  have hn : ‖lattice k‖ = (g : ℝ) * ‖lattice j‖ := by
    rw [hl, norm_smul, Real.norm_eq_abs, abs_of_pos hgn']
  refine ⟨j, ⟨hj0, hjg⟩, ?_, ?_⟩
  · rw [direction, direction, hn, hl, smul_smul]
    congr 1
    field_simp [ne_of_gt hgn']
  · rw [hn]
    exact le_mul_of_one_le_left (norm_nonneg _) hg'

public theorem project_smul (n v : Point d) (c : ℝ) : project n (c • v) = c • project n v := by
  rw [project, project, real_inner_smul_right, smul_sub, smul_smul]

public theorem project_lipschitz {n ν : Point d} (hn : ‖n‖ = 1) (hν : ‖ν‖ = 1) (v : Point d) :
    ‖project n v - project ν v‖ ≤ 2 * ‖n - ν‖ * ‖v‖ := by
  have he : project n v - project ν v =
      -(⟪n, v⟫ • (n - ν) + ⟪n - ν, v⟫ • ν) := by
    rw [project, project, smul_sub, inner_sub_left, sub_smul]
    abel
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hν, mul_one]
  have h := abs_real_inner_le_norm n v
  rw [hn, one_mul] at h
  calc
    _ ≤ ‖v‖ * ‖n - ν‖ + ‖n - ν‖ * ‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (abs_real_inner_le_norm _ _)
    _ = _ := by ring

public theorem fast_lower_at_center {j k : PhaseMode d} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : project (direction j) (phaseFreq k) ≠ 0) :
    2 * Real.pi * ‖lattice j‖⁻¹ ≤ ‖project (direction j) (phaseFreq k)‖ := by
  rw [phaseFreq, project_smul] at h ⊢
  rcases (RegLatticeSeparation.proof d j k hj hk).2.1 with he | he
  · change project (direction j) (lattice k) = 0 at he
    exact (h (by rw [he, smul_zero])).elim
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact he

public theorem slow_separated {n : Point d} {j k : PhaseMode d} (hjk : j ≠ k)
    (hn : ‖n‖ = 1) (hj : project n (phaseFreq j) = 0) (hk : project n (phaseFreq k) = 0) :
    2 * Real.pi ≤ |phaseA n j - phaseA n k| := by
  have hs : phaseFreq (j - k) = (phaseA n j - phaseA n k) • n := by
    rw [phaseFreq_sub, sub_smul]
    exact congrArg₂ (· - ·) (sub_eq_zero.mp hj) (sub_eq_zero.mp hk)
  have h := lattice_norm_ge (sub_ne_zero.mpr hjk)
  have he : ‖phaseFreq (j - k)‖ = |phaseA n j - phaseA n k| := by
    rw [hs, norm_smul, hn, mul_one, Real.norm_eq_abs]
  rw [← he, phaseFreq_norm]
  exact le_mul_of_one_le_right (by positivity) h

end BoundaryLayers.Ball
