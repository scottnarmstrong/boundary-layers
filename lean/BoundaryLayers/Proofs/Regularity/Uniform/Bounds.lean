/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Uniform.Core
import all BoundaryLayers.Proofs.Regularity.Points.Kernel
import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
import BoundaryLayers.Proofs.Regularity.LocalForm.Cap

/-! Finite bounds for the zeroth-order kernel. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Uniform

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The series constants bound the kernel at all unit normals, independently of the phase. -/
public theorem finite_kernel_bound (D : ℕ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ C : ℕ → ℕ → ℝ, ∃ A : ℝ, (0 ≤ A ∧ A ≤ L * table D 1 0 C) ∧
    ∀ {e K₀ B K}, KernelSeries (D := D) (W := W) C e K₀ B K →
      ∀ n, ‖n‖ = 1 → ∀ t, ‖K n t‖ ≤ A := by
  let I := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
  let w₀ (k : I) := (‖lattice k.1‖ ^ (D + 1 + 2))⁻¹
  have hw₀ (k : I) : 0 ≤ w₀ k := by dsimp [w₀]; positivity
  let L := 1 + ∑' k, w₀ k
  refine ⟨L, add_nonneg zero_le_one (tsum_nonneg hw₀), fun C => ?_⟩
  let w (k : I) := max 0 (C 0 (D + 1 + 2)) * (‖lattice k.1‖ ^ (D + 1 + 2))⁻¹
  have hw (k : I) : 0 ≤ w k := by dsimp [w]; positivity
  have hsum : Summable w := (LocalForm.summable_height (D + 1)).mul_left _
  refine ⟨max 0 (C 0 0) + ∑' k, w k, ⟨add_nonneg (le_max_left _ _) (tsum_nonneg hw), ?_⟩, ?_⟩
  · have h0 : max 0 (C 0 0) ≤ table D 1 0 C :=
      max_le (table_nonneg ..) ((le_abs_self _).trans (entry_zero_le D 1 0 C (i := 0) (by omega)))
    have h1 : max 0 (C 0 (D + 1 + 2)) ≤ table D 1 0 C := by
      refine max_le (table_nonneg ..) ((le_abs_self _).trans ?_)
      unfold table
      simp only [mul_zero, zero_add]
      exact (le_add_of_nonneg_left (abs_nonneg (C 0 0))).trans
        (Finset.single_le_sum (f := fun i => |C i 0| + |C i (D+1+2)|) (fun _ _ =>
            add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_range.mpr (by decide : 0 < 0 + 2)))
    have hsum' : (∑' k, w k) = max 0 (C 0 (D + 1 + 2)) * ∑' k, w₀ k := tsum_mul_left
    rw [hsum']
    exact (add_le_add h0 (mul_le_mul_of_nonneg_right h1 (tsum_nonneg hw₀))).trans_eq
      (by dsimp [L]; ring)

  · intro e K₀ B K hK n hn t
    have hb (k : I) (z) (hz : z ∈ polarDomain (Point D) ×ˢ univ) : ‖B k.1 z‖ ≤ w k := by
      simpa only [norm_iteratedFDeriv_zero] using
        (hK.profile_bound k.1 k.2 0 (D + 1 + 2) z hz).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hcone (k : I) : ‖capCone (direction k.1) (e k.1) (fun p => B k.1 (p, t)) n‖ ≤ w k := by
      rw [capCone]
      split_ifs
      · let p := (e k.1).toContinuousLinearMap.adjoint n
        by_cases hp : p = 0
        · simpa [cone, hp, p] using hw k
        by_cases hr : 1 / 2 ≤ ‖p‖
        · rw [show cone 0 (fun z => B k.1 (z, t)) p = 0 by
            rw [cone, sub_zero, hK.support k.1 k.2 _ (Series.coneCoords_mem hp) hr, smul_zero]]
          simpa using hw k
        · exact (PointExpansion.cone_bound (hb k) p t).trans
            (mul_le_of_le_one_left (hw k) (by linarith))
      · simpa using hw k
    have hbase : ‖K₀ (n, t)‖ ≤ max 0 (C 0 0) := by
      exact (by
        simpa only [norm_iteratedFDeriv_zero] using
          hK.bound 0 (n, t) ⟨by norm_num [shell, hn], mem_univ _⟩ :
          ‖K₀ (n, t)‖ ≤ C 0 0).trans (le_max_right _ _)
    have hrest := tsum_of_norm_bounded hsum.hasSum hcone
    rw [(hK.hasSum n hn t).tsum_eq] at hrest
    rw [← sub_add_cancel (K n t) (K₀ (n, t)), add_comm (max 0 (C 0 0))]
    exact (norm_add_le _ _).trans (add_le_add hrest hbase)

end BoundaryLayers.Uniform
