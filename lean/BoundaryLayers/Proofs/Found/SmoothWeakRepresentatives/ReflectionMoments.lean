/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Reflection moments for the smooth representative in PROOF §1.3,
as used in the local Sobolev argument at SZ17 L1359–1365. -/

noncomputable section

open Finset

namespace BoundaryLayers

private def node {n : ℕ} (i : Fin (n + 1)) : ℝ := -((i : ℕ) + 1 : ℝ)

private theorem node_le {n : ℕ} (i : Fin (n + 1)) : node i ≤ -1 := by
  unfold node
  linarith [show 0 ≤ ((i : ℕ) : ℝ) from Nat.cast_nonneg _]

private theorem unitMoment (n : ℕ) : ∃ w : Fin (n + 1) → ℝ,
    ∀ k ≤ n, ∑ i, w i * node i ^ k = if k = n then 1 else 0 := by
  let A := (Matrix.vandermonde (@node n)).transpose
  have hinj : Function.Injective (@node n) := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (show ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) by
      unfold node at hij
      linarith)
  have hA : IsUnit A.det := by
    rwa [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  let v : Fin (n + 1) → ℝ := fun j => if (j : ℕ) = n then 1 else 0
  let w := A⁻¹.mulVec v
  have hw : A.mulVec w = v := by
    rw [show w = A⁻¹.mulVec v by rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  refine ⟨w, fun k hk => ?_⟩
  simpa [A, v, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using
    congrFun hw (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))

private structure ReflectionBlock (n : ℕ) where
  coeff : Fin (n + 1) → ℝ
  scale : Fin (n + 1) → ℝ

private def ReflectionBlock.moment {n : ℕ} (b : ReflectionBlock n) (k : ℕ) : ℝ :=
  ∑ i, b.coeff i * b.scale i ^ k

private def ReflectionBlock.bound {n : ℕ} (b : ReflectionBlock n) (k : ℕ) : ℝ :=
  ∑ i, |b.coeff i| * (2 + |b.scale i|) ^ k

private theorem makeBlock (n : ℕ) (v : ℝ) :
    ∃ b : ReflectionBlock n, (∀ i, b.scale i ≤ -1) ∧
      (∀ k ≤ n, b.moment k = if k = n then v else 0) ∧
      (∀ k < n, b.bound k ≤ (1 / 2 : ℝ) ^ n) := by
  obtain ⟨w, hw⟩ := unitMoment n
  let X := ∑ i, |v * w i| * (2 + |node i|) ^ n
  let ε := (1 / 2 : ℝ) ^ n
  let R := 1 + X / ε
  have hε : 0 < ε := by positivity
  have hX : 0 ≤ X := by
    exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by positivity) _)
  have hR : 1 ≤ R := by
    exact le_add_of_nonneg_right (div_nonneg hX hε.le)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let b : ReflectionBlock n :=
    ⟨fun i => (v * w i) / R ^ n, fun i => R * node i⟩
  refine ⟨b, fun i => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (node_le i) hR₀.le).trans (by linarith)
  · have hs : b.moment k = (v * R ^ k / R ^ n) * (∑ i, w i * node i ^ k) := by
      rw [ReflectionBlock.moment, mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [b, mul_pow]
      ring
    rw [hs, hw k hk]
    split
    · rename_i e
      subst k
      rw [mul_one, mul_div_cancel_right₀ _ (pow_ne_zero _ hR₀.ne')]
    · rw [mul_zero]
  · calc
      b.bound k ≤ ∑ i, (|v * w i| * (2 + |node i|) ^ n) / R := by
        refine sum_le_sum fun i _ => ?_
        have hbase : 2 + |R * node i| ≤ R * (2 + |node i|) := by
          rw [abs_mul, abs_of_pos hR₀]
          linarith
        have hp : (2 + |R * node i|) ^ k ≤ R ^ (n - 1) * (2 + |node i|) ^ n := by
          calc
            _ ≤ (R * (2 + |node i|)) ^ k := pow_le_pow_left₀ (by positivity) hbase _
            _ = R ^ k * (2 + |node i|) ^ k := mul_pow _ _ _
            _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hR (by omega))
              (pow_le_pow_right₀ (by linarith [abs_nonneg (node i)]) hk.le)
              (by positivity) (by positivity)
        have hpow : R ^ n = R * R ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
        change |v * w i / R ^ n| * (2 + |R * node i|) ^ k ≤ _
        rw [abs_div, abs_of_pos (pow_pos hR₀ n)]
        refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
        rw [hpow]
        field_simp
      _ = X / R := by simp only [X, div_eq_mul_inv, sum_mul]
      _ ≤ ε := by
        rw [div_le_iff₀ hR₀]
        have hcancel : ε * (X / ε) = X := mul_div_cancel₀ X hε.ne'
        dsimp [R]
        linarith [mul_add ε 1 (X / ε)]

private def block (n : ℕ) : ReflectionBlock n :=
  (makeBlock n (1 - ∑ j ∈ (range n).attach, (block j.val).moment n)).choose
termination_by n
decreasing_by all_goals exact mem_range.mp j.property

private theorem block_spec (n : ℕ) :
    (∀ i, (block n).scale i ≤ -1) ∧
    (∀ k ≤ n, (block n).moment k =
      if k = n then 1 - ∑ j ∈ range n, (block j).moment n else 0) ∧
    (∀ k < n, (block n).bound k ≤ (1 / 2 : ℝ) ^ n) := by
  have hsum : (∑ j ∈ (range n).attach, (block j.val).moment n) =
      ∑ j ∈ range n, (block j).moment n := sum_attach (range n) (fun j : ℕ => (block j).moment n)
  rw [block]
  simpa only [hsum] using
    (makeBlock n (1 - ∑ j ∈ (range n).attach, (block j.val).moment n)).choose_spec

/-- Finite reflection blocks. All moments close after a finite sum, and the higher
blocks have geometric bounds at any fixed derivative order. -/
public theorem exists_smoothReflectionMoments :
    ∃ (a c : (n : ℕ) → Fin (n + 1) → ℝ),
      (∀ n i, a n i ≤ -1) ∧
      (∀ k, ∑ n ∈ range (k + 1), ∑ i, c n i * a n i ^ k = 1) ∧
      (∀ n k, k < n → ∑ i, c n i * a n i ^ k = 0) ∧
      (∀ k, Summable (fun n => ∑ i, |c n i| * (2 + |a n i|) ^ k)) := by
  refine ⟨fun n => (block n).scale, fun n => (block n).coeff,
    fun n => (block_spec n).1, fun k => ?_, fun n k hk => ?_, fun k => ?_⟩
  · change ∑ n ∈ range (k + 1), (block n).moment k = 1
    rw [sum_range_succ, (block_spec k).2.1 k le_rfl, ite_eq_left rfl]
    ring
  · exact ((block_spec n).2.1 k hk.le).trans (ite_eq_right hk.ne)
  · apply Summable.of_norm_bounded_eventually
      (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    change ‖(block n).bound k‖ ≤ (1 / 2 : ℝ) ^ n
    have hb : 0 ≤ (block n).bound k := by
      unfold ReflectionBlock.bound
      exact sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [abs_nonneg ((block n).scale i)]) _)
    rw [Real.norm_of_nonneg hb]
    exact (block_spec n).2.2 k hn

end BoundaryLayers
