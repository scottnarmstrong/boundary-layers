/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import Mathlib.Algebra.Order.Floor.Semiring

/-! Integer bounds for the finite derivative estimates. -/

namespace BoundaryLayers.Order

theorem coeffBound_weaken {d m i j : ℕ} {A : Coeff d m} {t u : ℝ}
    (h : CoefficientBound j t A) (hij : i ≤ j) (htu : t ≤ u) :
    CoefficientBound i u A :=
  fun r hr x hx k l α β => (h r (hr.trans hij) x hx k l α β).trans htu

noncomputable def coeffBudget {d m : ℕ} (A : Coeff d m) (i : ℕ) : ℕ :=
  open Classical in
  if h : ∃ n : ℕ, CoefficientBound i n A then Nat.find h else 0

theorem budget_bound {d m i : ℕ} {A : Coeff d m} {t : ℝ}
    (h : CoefficientBound i t A) : CoefficientBound i (coeffBudget A i) A := by
  classical
  have hb : ∃ n : ℕ, CoefficientBound i n A :=
    ⟨⌈t⌉₊, coeffBound_weaken h le_rfl (Nat.le_ceil _)⟩
  rw [coeffBudget, dite_eq_left hb]
  exact Nat.find_spec hb

theorem budget_le {d m i j : ℕ} {A : Coeff d m} {t : ℝ}
    (h : CoefficientBound j t A) (hij : i ≤ j) : coeffBudget A i ≤ ⌈t⌉₊ := by
  classical
  let hh := coeffBound_weaken h hij (Nat.le_ceil t)
  have hb : ∃ n : ℕ, CoefficientBound i n A := ⟨⌈t⌉₊, hh⟩
  rw [coeffBudget, dite_eq_left hb]
  exact Nat.find_min' hb hh

noncomputable def budgetSum (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (⌈t⌉₊ + 1), |f i|

theorem budgetSum_nonneg (f : ℕ → ℝ) (t : ℝ) : 0 ≤ budgetSum f t :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem le_budgetSum {f : ℕ → ℝ} {i : ℕ} {t : ℝ} (hi : i ≤ ⌈t⌉₊) :
    f i ≤ budgetSum f t :=
  (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (f j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem norm_le_of_order {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {x : PhaseMode d → F} {s t : ℕ} (hst : s ≤ t) (ht : ModeSobolev t x) :
    phaseNorm s x ≤ phaseNorm t x := by
  have h (k : PhaseMode d) : (phaseWeight 1 (s : ℤ) k * ‖x k‖) ^ 2 ≤
      (phaseWeight 1 (t : ℤ) k * ‖x k‖) ^ 2 := by
    simp only [phaseWeight, one_mul, zpow_natCast]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact pow_le_pow_right₀ (by linarith [norm_nonneg (lattice k)]) hst
  unfold ModeSobolev at ht
  exact Real.sqrt_le_sqrt (Summable.tsum_le_tsum h
    (ht.of_nonneg_of_le (fun _ => sq_nonneg _) h) ht)

end BoundaryLayers.Order
