/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.CauSeq.BigOperators
import Mathlib.Tactic.Ring

/-! Combining truncated expansions. -/

open Finset

namespace BoundaryLayers.PointsNorm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Group the paired Taylor coefficients by their total degree. -/
public theorem sum_total_degree (b : ℕ → ℕ → F) (l : ℕ) (r : ℝ) :
    (∑ i ∈ range (l + 1), r ^ i • ∑ j ∈ range (l + 1 - i), r ^ j • b i j) =
      ∑ n ∈ range (l + 1), r ^ n • ∑ i ∈ range (n + 1), b i (n - i) := by
  simp only [Finset.smul_sum, smul_smul]
  rw [← Finset.sum_range_diag_flip (l + 1) (fun i j => (r ^ i * r ^ j) • b i j)]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- Sum the remainders of the Taylor expansions of the paired coefficients. -/
public theorem combine_remainders (b : ℕ → ℕ → F) (p : ℕ → F) (l : ℕ) {r : ℝ}
    (hr : 0 ≤ r) {A : ℕ → ℝ} {G : ℝ}
    (h : ∀ i ≤ l, ‖p i - ∑ j ∈ range (l + 1 - i), r ^ j • b i j‖ ≤ A i * G * r ^ (l + 1 - i)) :
    ‖(∑ i ∈ range (l + 1), r ^ i • p i) -
        ∑ n ∈ range (l + 1), r ^ n • ∑ i ∈ range (n + 1), b i (n - i)‖ ≤
      (∑ i ∈ range (l + 1), A i) * G * r ^ (l + 1) := by
  rw [← sum_total_degree, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hil := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hr _)]
  calc
    _ ≤ r ^ i * (A i * G * r ^ (l + 1 - i)) := mul_le_mul_of_nonneg_left (h i hil) (pow_nonneg hr _)
    _ = _ := by
      rw [show r ^ i * (A i * G * r ^ (l + 1 - i)) =
        A i * G * (r ^ i * r ^ (l + 1 - i)) by ring, ← pow_add, Nat.add_sub_of_le (by omega)]

/-- Two full families of polar coefficients agree along a given ray. -/
public theorem polar_coefficients_unique {f : ℝ → F} {a b : ℕ → F} {δ : ℝ}
    (hδ : 0 < δ) {A B : ℕ → ℝ}
    (ha : ∀ l r, 0 < r → r < δ → ‖f r - ∑ i ∈ range (l + 1), r ^ i • a i‖ ≤ A l * r ^ (l + 1))
    (hb : ∀ l r, 0 < r → r < δ → ‖f r - ∑ i ∈ range (l + 1), r ^ i • b i‖ ≤ B l * r ^ (l + 1)) :
    a = b := by
  funext l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra! hn
    have hn' : 0 < ‖a l - b l‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    let P := |A l| + |B l| + 1
    have hP : 0 < P := by dsimp [P]; positivity
    let r := min (δ / 2) (‖a l - b l‖ / (2 * P))
    have hr : 0 < r := lt_min (by positivity) (div_pos hn' (by positivity))
    have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
    have hsmall : P * r ≤ ‖a l - b l‖ / 2 := by
      have hle := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (‖a l - b l‖ / (2 * P))) hP.le
      exact hle.trans_eq (by field_simp)
    have hs : (∑ i ∈ range l, r ^ i • a i) = ∑ i ∈ range l, r ^ i • b i :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    have he : r ^ l • (a l - b l) =
        (f r - ∑ i ∈ range (l + 1), r ^ i • b i) -
          (f r - ∑ i ∈ range (l + 1), r ^ i • a i) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hs, smul_sub]
      abel
    have ht := (norm_sub_le _ _).trans (add_le_add (hb l r hr hrδ) (ha l r hr hrδ))
    rw [← he, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _), ← add_mul, pow_succ] at ht
    have hlt : ‖a l - b l‖ ≤ (B l + A l) * r := by
      apply le_of_mul_le_mul_left _ (pow_pos hr l)
      exact ht.trans_eq (by ring)
    have hab : B l + A l ≤ P := by dsimp [P]; linarith [le_abs_self (A l), le_abs_self (B l)]
    have hb := hlt.trans ((mul_le_mul_of_nonneg_right hab hr.le).trans hsmall)
    linarith

end BoundaryLayers.PointsNorm
