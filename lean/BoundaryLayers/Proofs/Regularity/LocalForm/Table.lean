/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Kernel

/-! The finite table of kernel derivatives used in the local form. -/

noncomputable section

namespace BoundaryLayers.LocalForm

/-- Orders through `j`, together with the fixed summable height exponent. -/
@[expose] public def tableRadius (D j : ℕ) : ℕ := max (j + 1) (D + 4)

/-- All entries used at order `j` are controlled by the prescribed finite table sum. -/
public theorem le_table_sum (D j : ℕ) (C : ℕ → ℕ → ℝ) {i N : ℕ}
    (hi : i ≤ j) (hN : N ≤ D + 3) :
    C i N ≤ ∑ p ∈ Finset.range (tableRadius D j), ∑ q ∈ Finset.range (tableRadius D j), |C p q| := by
  have hip : i ∈ Finset.range (tableRadius D j) :=
    Finset.mem_range.mpr ((Nat.lt_succ_of_le hi).trans_le (le_max_left _ _))
  have hNp : N ∈ Finset.range (tableRadius D j) :=
    Finset.mem_range.mpr ((Nat.lt_succ_of_le hN).trans_le (le_max_right _ _))
  exact (le_abs_self _).trans ((Finset.single_le_sum (fun q _ => abs_nonneg (C i q)) hNp).trans
    (Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg (C p q)) hip))

end BoundaryLayers.LocalForm
