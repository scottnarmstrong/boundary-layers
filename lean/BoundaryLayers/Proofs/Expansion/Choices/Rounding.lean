/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Choices

/-! Rational directions near a given direction. Expansion paper, Lemma 3.1. -/

open Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.Choices

variable {d : ℕ}

private theorem lattice_apply (k : Fin d → ℤ) (i : Fin d) : lattice k i = (k i : ℝ) := rfl

private theorem lattice_zero : lattice (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [lattice_apply]

private theorem lattice_neg (k : Fin d → ℤ) : lattice (-k) = -lattice k := by
  ext i
  simp [lattice_apply]

private theorem norm_lattice_sq (k : Fin d → ℤ) :
    ‖lattice k‖ ^ 2 = ((∑ i, k i ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rfl

private theorem inner_lattice (k k' : Fin d → ℤ) :
    inner ℝ (lattice k) (lattice k') = ((∑ i, k i * k' i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by simp [lattice_apply, mul_comm]

private theorem one_le_norm_lattice {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ ‖lattice k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have h1 : (1 : ℝ) ≤ ‖lattice k i‖ := by
    rw [lattice_apply, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hi
  exact h1.trans (PiLp.norm_apply_le _ i)

/-- The square of the norm of the projection of `v` along a unit vector. -/
private theorem norm_project_sq {ν : Point d} (hν : ‖ν‖ = 1) (v : Point d) :
    ‖project ν v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ ν v ^ 2 := by
  rw [project, norm_sub_sq_real, norm_smul, real_inner_smul_right, hν, real_inner_comm,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The projection of a lattice vector along a lattice direction is zero or not small. -/
private theorem one_le_mul_norm_project {k k' : Fin d → ℤ} (hk : k ≠ 0)
    (h : project (‖lattice k‖⁻¹ • lattice k) (lattice k') ≠ 0) :
    1 ≤ ‖lattice k‖ * ‖project (‖lattice k‖⁻¹ • lattice k) (lattice k')‖ := by
  have hpos : 0 < ‖lattice k‖ := one_pos.trans_le (one_le_norm_lattice hk)
  have hν : ‖‖lattice k‖⁻¹ • lattice k‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  set P := ‖project (‖lattice k‖⁻¹ • lattice k) (lattice k')‖ with hP
  have hPpos : 0 < P := norm_pos_iff.2 h
  have hsq : (‖lattice k‖ * P) ^ 2
      = (((∑ i, k i ^ 2) * (∑ i, k' i ^ 2) - (∑ i, k i * k' i) ^ 2 : ℤ) : ℝ) := by
    rw [mul_pow, hP, norm_project_sq hν, real_inner_smul_left, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, ← norm_lattice_sq, ← norm_lattice_sq, ← inner_lattice]
    field_simp
  have h0 : (0 : ℝ) < (‖lattice k‖ * P) ^ 2 := by positivity
  rw [hsq] at h0
  have h1 : (1 : ℤ) ≤ (∑ i, k i ^ 2) * (∑ i, k' i ^ 2) - (∑ i, k i * k' i) ^ 2 := by
    exact_mod_cast h0
  have h2 : (1 : ℝ) ≤ (‖lattice k‖ * P) ^ 2 := by
    rw [hsq]
    exact_mod_cast h1
  have h3 : 0 ≤ ‖lattice k‖ * P := by positivity
  nlinarith

/-- Rounding the coordinates of `a n₀` to integers. -/
private theorem exists_round {n₀ : Point d} (hn : ‖n₀‖ = 1) {a : ℝ} (ha : (d : ℝ) ≤ a) (ha1 : 1 ≤ a) :
    ∃ k : Fin d → ℤ, k ≠ 0 ∧ a / 2 ≤ ‖lattice k‖ ∧ ‖lattice k‖ ≤ 2 * a ∧
      ‖‖lattice k‖⁻¹ • lattice k - n₀‖ ≤ 2 * d / a := by
  have ha0 : 0 < a := one_pos.trans_le ha1
  set k : Fin d → ℤ := fun i => round (a * n₀ i) with hk
  have he : ‖lattice k - a • n₀‖ ≤ (d : ℝ) / 2 := by
    have h1 : ‖lattice k - a • n₀‖ ^ 2 ≤ (d : ℝ) / 4 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h2 : ∀ i, ((lattice k - a • n₀) i) ^ 2 ≤ 1 / 4 := fun i => by
        have h3 : |a * n₀ i - (round (a * n₀ i) : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have h4 : (lattice k - a • n₀) i = -(a * n₀ i - (round (a * n₀ i) : ℝ)) := by
          simp [lattice_apply, hk]
        rw [h4, neg_sq, ← sq_abs]
        nlinarith [abs_nonneg (a * n₀ i - (round (a * n₀ i) : ℝ))]
      refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
      simp [div_eq_mul_inv]
    have h5 : (d : ℝ) / 4 ≤ ((d : ℝ) / 2) ^ 2 := by
      have h6 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans h5)
  have han : ‖a • n₀‖ = a := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg ha0.le]
  have hdiff : |‖lattice k‖ - a| ≤ (d : ℝ) / 2 := by
    have := abs_norm_sub_norm_le (lattice k) (a • n₀)
    rw [han] at this
    exact this.trans he
  have hlow : a / 2 ≤ ‖lattice k‖ := by
    have := (abs_le.1 hdiff).1
    linarith
  have hup : ‖lattice k‖ ≤ 2 * a := by
    have := (abs_le.1 hdiff).2
    linarith
  have hpos : 0 < ‖lattice k‖ := lt_of_lt_of_le (by positivity) hlow
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, lattice_zero, norm_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨k, hk0, hlow, hup, ?_⟩
  set v := lattice k with hv
  have h1 : ‖‖v‖⁻¹ • v - a⁻¹ • v‖ = |‖v‖ - a| / a := by
    have h2 : (‖v‖⁻¹ - a⁻¹) * ‖v‖ = (a - ‖v‖) / a := by
      field_simp
    have h3 : |‖v‖⁻¹ - a⁻¹| * ‖v‖ = |(‖v‖⁻¹ - a⁻¹) * ‖v‖| := by rw [abs_mul, abs_norm]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, h3, h2, abs_div, abs_of_pos ha0, abs_sub_comm]
  have h3 : ‖a⁻¹ • v - n₀‖ = ‖v - a • n₀‖ / a := by
    have : a⁻¹ • v - n₀ = a⁻¹ • (v - a • n₀) := by
      rw [smul_sub, inv_smul_smul₀ ha0.ne']
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha0.le), inv_mul_eq_div]
  calc ‖‖v‖⁻¹ • v - n₀‖ ≤ ‖‖v‖⁻¹ • v - a⁻¹ • v‖ + ‖a⁻¹ • v - n₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (d : ℝ) / 2 / a + (d : ℝ) / 2 / a := by
        rw [h1, h3]
        gcongr
    _ ≤ 2 * d / a := by
        rw [← add_div]
        gcongr
        have : (0 : ℝ) ≤ d := by positivity
        linarith

/-- Two unit vectors at an acute angle are controlled by the projection. -/
private theorem norm_sub_le_project {μ ν : Point d} (hμ : ‖μ‖ = 1) (hν : ‖ν‖ = 1)
    (h : 0 ≤ inner ℝ μ ν) : ‖μ - ν‖ ≤ 2 * ‖project μ ν‖ := by
  have h1 : inner ℝ μ ν ≤ 1 := by
    have := real_inner_le_norm μ ν
    rwa [hμ, hν, one_mul] at this
  have h2 : ‖μ - ν‖ ^ 2 = 2 - 2 * inner ℝ μ ν := by
    rw [norm_sub_sq_real, hμ, hν]
    ring
  have h3 : ‖project μ ν‖ ^ 2 = 1 - inner ℝ μ ν ^ 2 := by
    rw [norm_project_sq hμ, hν, one_pow]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, h2, h3]
  nlinarith

end BoundaryLayers.Choices

namespace BoundaryLayers

open Choices

/-- Expansion paper, Lemma 3.1. -/
public theorem Expansion.Rounding.proof : Expansion.Rounding.Stmt := by
  intro d _
  refine ⟨4 * d + 2, by positivity, ((d : ℝ) + 1)⁻¹, by positivity, ?_⟩
  intro n₀ hn q hq
  obtain ⟨hq0, hqle⟩ := hq
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq1 : q ≤ 1 := hqle.trans (inv_le_one_of_one_le₀ (by linarith))
  have hinv : (d : ℝ) + 1 ≤ q⁻¹ := by
    have := inv_anti₀ hq0 hqle
    rwa [inv_inv] at this
  have hinv1 : (1 : ℝ) ≤ q⁻¹ := by linarith
  set a := (q ^ 2)⁻¹ with ha
  have haq : a = q⁻¹ ^ 2 := by rw [ha, inv_pow]
  have hqa : q⁻¹ ≤ a := by
    rw [haq]
    exact le_self_pow₀ hinv1 two_ne_zero
  have h2a : 2 * (d : ℝ) / a = 2 * d * q ^ 2 := by rw [ha, div_inv_eq_mul]
  obtain ⟨k₀, hk₀, hlow, hup, hnear⟩ := exists_round hn (a := a) (by linarith) (hinv1.trans hqa)
  rw [h2a] at hnear
  set μ := ‖lattice k₀‖⁻¹ • lattice k₀ with hμdef
  have hpos₀ : 0 < ‖lattice k₀‖ := one_pos.trans_le (one_le_norm_lattice hk₀)
  have hμ : ‖μ‖ = 1 := by rw [hμdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos₀.ne']
  have hnear' : ‖n₀ - μ‖ ≤ 2 * d * q ^ 2 := by rwa [norm_sub_rev]
  by_cases hA : ∃ k : Fin d → ℤ, k ≠ 0 ∧ ‖lattice k‖ ≤ q⁻¹ ∧ ‖project μ (lattice k)‖ < q
  · obtain ⟨k, hk, hkq, hproj, hsign⟩ : ∃ k : Fin d → ℤ, k ≠ 0 ∧ ‖lattice k‖ ≤ q⁻¹ ∧
        ‖project μ (lattice k)‖ < q ∧ 0 ≤ inner ℝ μ (lattice k) := by
      obtain ⟨k, hk, hkq, hproj⟩ := hA
      rcases le_total 0 (inner ℝ μ (lattice k)) with h | h
      · exact ⟨k, hk, hkq, hproj, h⟩
      · refine ⟨-k, neg_ne_zero.2 hk, by rwa [lattice_neg, norm_neg], ?_, ?_⟩
        · have : project μ (lattice (-k)) = -project μ (lattice k) := by
            rw [lattice_neg, project, project, inner_neg_right, neg_smul]
            abel
          rwa [this, norm_neg]
        · rw [lattice_neg, inner_neg_right]
          linarith
    have hT1 := one_le_norm_lattice hk
    have hT0 : 0 < ‖lattice k‖ := one_pos.trans_le hT1
    refine ⟨‖lattice k‖, k, hT1, hkq, hk, by linarith, ?_⟩
    intro ν
    have hν : ‖ν‖ = 1 := by
      simp only [ν]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hT0.ne']
    have hμν : ‖μ - ν‖ ≤ 2 * q / ‖lattice k‖ := by
      refine (norm_sub_le_project hμ hν ?_).trans ?_
      · simp only [ν]
        rw [real_inner_smul_right]
        positivity
      · have : project μ ν = ‖lattice k‖⁻¹ • project μ (lattice k) := by
          simp only [ν, project, real_inner_smul_right, smul_sub, smul_smul]
        rw [this, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, ← mul_div_assoc]
        gcongr
    have hqT : q ^ 2 ≤ q / ‖lattice k‖ := by
      rw [le_div_iff₀ hT0]
      have h1 : q * ‖lattice k‖ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hkq hq0.le
        rwa [mul_inv_cancel₀ hq0.ne'] at this
      nlinarith
    refine ⟨?_, ?_⟩
    · calc ‖n₀ - ν‖ ≤ ‖n₀ - μ‖ + ‖μ - ν‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * d * (q / ‖lattice k‖) + 2 * q / ‖lattice k‖ := by
            refine add_le_add (hnear'.trans ?_) hμν
            gcongr
        _ ≤ (4 * d + 2) * q / ‖lattice k‖ := by
            rw [← mul_div_assoc, ← add_div]
            gcongr
            nlinarith
    · intro k' hk'
      have h1 := one_le_mul_norm_project hk hk'
      have hk'0 : k' ≠ 0 := by
        rintro rfl
        exact hk' (by simp [project, lattice_zero])
      have h2 := one_le_norm_lattice hk'0
      have h3 : ‖lattice k‖⁻¹ ≤ ‖project ν (lattice k')‖ := by
        rw [inv_le_iff_one_le_mul₀' hT0]
        exact h1
      refine le_trans (inv_anti₀ hT0 ?_) h3
      nlinarith
  · have hk₀le : ‖lattice k₀‖ ≤ 2 * (q ^ 2)⁻¹ := hup
    refine ⟨q⁻¹, k₀, hinv1, le_rfl, hk₀, hk₀le, ?_⟩
    intro ν
    have hνμ : ν = μ := rfl
    refine ⟨?_, ?_⟩
    · rw [hνμ, div_inv_eq_mul, mul_assoc, ← sq]
      refine hnear'.trans ?_
      gcongr
      linarith
    · intro k' hk'
      have hk'0 : k' ≠ 0 := by
        rintro rfl
        exact hk' (by simp [project, lattice_zero])
      have h2 := one_le_norm_lattice hk'0
      have h2' : 0 < ‖lattice k'‖ := one_pos.trans_le h2
      rcases le_or_gt ‖lattice k'‖ q⁻¹ with hs | hs
      · have h3 : q ≤ ‖project ν (lattice k')‖ := by
          rw [hνμ]
          exact not_lt.1 fun h => hA ⟨k', hk'0, hs, h⟩
        refine le_trans ?_ h3
        have h4 : q⁻¹ ≤ 2 * q⁻¹ * ‖lattice k'‖ := by
          have : 0 < q⁻¹ := inv_pos.2 hq0
          nlinarith
        have := inv_anti₀ (inv_pos.2 hq0) h4
        rwa [inv_inv] at this
      · have h1 := one_le_mul_norm_project hk₀ hk'
        have h3 : ‖lattice k₀‖⁻¹ ≤ ‖project ν (lattice k')‖ := by
          rw [inv_le_iff_one_le_mul₀' hpos₀]
          exact h1
        refine le_trans (inv_anti₀ hpos₀ (hk₀le.trans ?_)) h3
        rw [← ha, haq, sq, ← mul_assoc]
        gcongr

end BoundaryLayers
