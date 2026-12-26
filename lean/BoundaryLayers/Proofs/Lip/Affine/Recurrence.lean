/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Iteration
import Mathlib.Analysis.ODE.DiscreteGronwall

/-! The finite form of the excess iteration from SLN L9834–9859 and PROOF §2.3. -/

noncomputable section

namespace BoundaryLayers

public theorem LipFiniteIteration.proof : LipFiniteIteration.Stmt := by
  intro K E hK hE
  let M := max 1 (4 * K)
  have hM : 1 ≤ M := le_max_left _ _
  have hMp : 0 < M := by linarith
  have hKM : K / M ≤ 1 / 4 := (div_le_iff₀ hMp).mpr (by linarith [le_max_right 1 (4 * K)])
  refine ⟨M * Real.exp (M * E), mul_pos hMp (Real.exp_pos _), ?_⟩
  intro N X P e g hXP heg he hX hP j hj
  let Y := fun i => X i + P i / M
  let Z := fun i => Y (min i N)
  let a := fun i => if i < N then M * e i else 0
  let b := fun i => if i < N then g i else 0
  have hscale (i : ℕ) (hi : i ≤ N) : X i + P i ≤ M * Y i := by
    have hm : M * (P i / M) = P i := by field_simp
    dsimp [Y]
    rw [mul_add, hm]
    linarith [mul_le_mul_of_nonneg_right hM (hXP i hi).1]
  have ha (i : ℕ) : 0 ≤ a i := by
    by_cases hi : i < N
    · simpa [a, hi] using mul_nonneg hMp.le (heg i hi).1
    · simp [a, hi]
  have hb (i : ℕ) : 0 ≤ b i := by
    by_cases hi : i < N
    · simpa [b, hi] using (heg i hi).2
    · simp [b, hi]
  have hstep (i : ℕ) : Z (i + 1) ≤ (1 + a i) * Z i + b i := by
    by_cases hi : i < N
    · simp only [Z, min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le, a, b, ite_eq_left hi]
      have hp := div_le_div_of_nonneg_right (hP i hi) hMp.le
      rw [add_div, show K * X i / M = (K / M) * X i by ring] at hp
      have hsmall := mul_le_mul_of_nonneg_right hKM (hXP i hi.le).1
      have herr := mul_le_mul_of_nonneg_left (hscale i hi.le) (heg i hi).1
      dsimp [Y] at herr ⊢
      linarith [hX i hi, hp, hsmall, herr, (hXP i hi.le).1]
    · have hn : N ≤ i := Nat.le_of_not_lt hi
      simp [Z, a, b, hi, min_eq_right hn, min_eq_right (hn.trans (Nat.le_succ i))]
  have hZ0 : 0 ≤ Z 0 := by
    simpa [Z, Y] using add_nonneg (hXP 0 (Nat.zero_le N)).1
      (div_nonneg (hXP 0 (Nat.zero_le N)).2 hMp.le)
  have hgrow := discrete_gronwall (n₀ := 0) hZ0 (fun i _ => hstep i)
    (fun i _ => ha i) (fun i _ => hb i) (Nat.zero_le j)
  rw [Nat.Ico_zero_eq_range] at hgrow
  have hsumA : (∑ i ∈ Finset.range j, a i) ≤ M * E := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, a i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun i _ _ => ha i)
      _ = M * ∑ i ∈ Finset.range N, e i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      _ ≤ _ := mul_le_mul_of_nonneg_left he hMp.le
  have hsumB : (∑ i ∈ Finset.range j, b i) ≤ ∑ i ∈ Finset.range N, g i := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, b i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun i _ _ => hb i)
      _ = _ := Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have hinit : Z 0 ≤ X 0 + P 0 := by
    have hp := (hXP 0 (Nat.zero_le N)).2
    have hdiv : P 0 / M ≤ P 0 := (div_le_iff₀ hMp).mpr
      (by simpa using mul_le_mul_of_nonneg_left hM hp)
    simpa [Z, Y] using add_le_add_left hdiv (X 0)
  calc
    X j + P j ≤ M * Z j := by simpa [Z, min_eq_left hj] using hscale j hj
    _ ≤ M * ((Z 0 + ∑ i ∈ Finset.range j, b i) *
        Real.exp (∑ i ∈ Finset.range j, a i)) := mul_le_mul_of_nonneg_left hgrow hMp.le
    _ ≤ M * ((X 0 + P 0 + ∑ i ∈ Finset.range N, g i) * Real.exp (M * E)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (add_le_add hinit hsumB) (Real.exp_le_exp.mpr hsumA)
          (Real.exp_pos _).le (add_nonneg (add_nonneg (hXP 0 (Nat.zero_le N)).1 (hXP 0 (Nat.zero_le N)).2)
            (Finset.sum_nonneg fun i hi => (heg i (Finset.mem_range.mp hi)).2))) hMp.le
    _ = _ := by ring

end BoundaryLayers
