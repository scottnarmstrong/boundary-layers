/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Axis
import Mathlib.Analysis.SpecificLimits.Normed

/-! NOTE §5, dyadic depths. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

private theorem dyadic_term (p : ℝ) (hp : 0 < p) (j : ℕ) :
    Real.sqrt (2 ^ j : ℝ) * phaseModulus p ((2 : ℝ) ^ j)⁻¹ =
      min (Real.sqrt p * Real.sqrt 2 ^ j)
        (Real.sqrt p * Real.sqrt 2 ^ j)⁻¹ := by
  have hr : 0 < Real.sqrt (2 : ℝ) := by positivity
  have ha : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsqrt : Real.sqrt (2 ^ j : ℝ) = Real.sqrt 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [hsqrt, phaseModulus,
    mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · ring
  · have he : (2 : ℝ) ^ j = (Real.sqrt 2 ^ j) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [he]
    field_simp

private theorem geometric_split (a r : ℝ) (ha : 0 < a) (hr : 1 < r) :
    Summable (fun j : ℕ => min (a * r ^ j) (a * r ^ j)⁻¹) ∧
      (∑' j : ℕ, min (a * r ^ j) (a * r ^ j)⁻¹) ≤
        r / (r - 1) + (1 - r⁻¹)⁻¹ := by
  have hr0 : 0 < r := by linarith
  let f : ℕ → ℝ := fun j => min (a * r ^ j) (a * r ^ j)⁻¹
  have hf : ∀ j, 0 ≤ f j := fun j => le_min (by positivity) (by positivity)
  have hs : Summable f := by
    apply Summable.of_nonneg_of_le hf (fun j => min_le_right _ _)
    simpa [mul_inv_rev, inv_pow, mul_comm] using
      (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
        (inv_lt_one_of_one_lt₀ hr)).mul_left a⁻¹
  have hex : ∃ N : ℕ, 1 ≤ a * r ^ N ∧ (N = 0 ∨ a * r ^ N ≤ r) := by
    by_cases h : 1 ≤ a
    · exact ⟨0, by simpa using h, Or.inl rfl⟩
    · obtain ⟨J, hJ, hJ'⟩ := exists_nat_pow_near
        (show 1 ≤ a⁻¹ from one_le_inv_iff₀.mpr ⟨ha, le_of_not_ge h⟩) hr
      refine ⟨J + 1, ?_, Or.inr ?_⟩
      · have hh := (div_lt_iff₀ ha).mp (show 1 / a < r ^ (J + 1) by simpa using hJ')
        nlinarith
      · rw [pow_succ, ← mul_assoc]
        have h := (le_div_iff₀ ha).mp (show r ^ J ≤ 1 / a by simpa using hJ)
        nlinarith
  obtain ⟨N, hN, hN'⟩ := hex
  have hprefix : ∀ n : ℕ, (∑ j ∈ Finset.range n, f j) ≤
      a * r ^ n / (r - 1) := by
    intro n
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hterm : f n ≤ a * r ^ n := min_le_left _ _
      apply (le_div_iff₀ (sub_pos.mpr hr)).2
      have hih := (le_div_iff₀ (sub_pos.mpr hr)).1 ih
      nlinarith
  have hpre : (∑ j ∈ Finset.range N, f j) ≤ r / (r - 1) := by
    rcases hN' with rfl | h
    · simp; positivity
    · exact (hprefix N).trans (div_le_div_of_nonneg_right h (by linarith))
  have htail : (∑' j : ℕ, f (j + N)) ≤ (1 - r⁻¹)⁻¹ := by
    have hg := summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
      (inv_lt_one_of_one_lt₀ hr)
    rw [← tsum_geometric_of_lt_one (inv_nonneg.mpr hr0.le)
      (inv_lt_one_of_one_lt₀ hr)]
    apply ((summable_nat_add_iff N).2 hs).tsum_le_tsum _ hg
    intro j
    calc
      f (j + N) ≤ (a * r ^ (j + N))⁻¹ := min_le_right _ _
      _ = (a * r ^ N)⁻¹ * r⁻¹ ^ j := by simp only [pow_add, mul_inv_rev, inv_pow]; ring
      _ ≤ r⁻¹ ^ j := by
        exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hN)
  refine ⟨hs, ?_⟩
  change (∑' j, f j) ≤ _
  rw [← hs.sum_add_tsum_nat_add N]
  exact add_le_add hpre htail

public theorem PhaseModulusSum.proof : PhaseModulusSum.Stmt := by
  let r := Real.sqrt 2
  have hr : 1 < r := by
    dsimp [r]
    exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hri := inv_lt_one_of_one_lt₀ hr
  have hr0 : 0 < r := by linarith
  have hsub : 0 < r - 1 := by linarith
  have hsubi : 0 < 1 - r⁻¹ := by linarith
  have hC : 0 < r / (r - 1) + (1 - r⁻¹)⁻¹ := by positivity
  refine ⟨_, hC, ?_⟩
  intro p hp
  rcases hp.eq_or_lt with h | h
  · subst p
    simp [phaseModulus, hC.le]
  · simp_rw [dyadic_term p h]
    obtain ⟨hs, hb⟩ := geometric_split (Real.sqrt p) r (Real.sqrt_pos.2 h) hr
    exact ⟨hs.hasSum, hb⟩

end BoundaryLayers
