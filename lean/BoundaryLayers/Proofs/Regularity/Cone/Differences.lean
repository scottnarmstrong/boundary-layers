/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import Mathlib.Analysis.Calculus.MeanValue

/-! Finite differences of one cone, using the pointwise bounds for its derivatives. -/

open Set
open scoped ContDiff

namespace BoundaryLayers
namespace Cone

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem add_smul_mem_of_le {s : Set E} (hc : Convex ℝ s) {x h : E} {t L : ℝ}
    (hx : x ∈ s) (hy : x + L • h ∈ s) (hL : 0 < L) (ht : 0 ≤ t) (htL : t ≤ L) :
    x + t • h ∈ s := by
  have hp := hc.add_smul_mem hx hy
    (t := t / L) ⟨div_nonneg ht hL.le, (div_le_one hL).mpr htL⟩
  rwa [smul_smul, div_mul_cancel₀ _ hL.ne'] at hp

private theorem diff_le (j : ℕ) {s : Set E} {f : E → V} {x h : E} {M : ℝ}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hM : ∀ y ∈ s, ‖iteratedFDeriv ℝ j f y‖ ≤ M)
    (hx : x ∈ s) (hy : x + (j : ℝ) • h ∈ s) :
    ‖((fwdDiff h)^[j] f) x‖ ≤ M * ‖h‖ ^ j := by
  induction j generalizing s f M with
  | zero => simpa using hM x hx
  | succ j ih =>
    let t := s ∩ (fun y ↦ y + h) ⁻¹' s
    have ht : IsOpen t := hs.inter (hs.preimage (continuous_id.add continuous_const))
    have hct : Convex ℝ t := hc.inter (hc.translate_preimage_left h)
    have hft : ContDiffOn ℝ ∞ (fwdDiff h f) t :=
      (hf.comp (contDiffOn_id.add contDiffOn_const) (fun _ hz ↦ hz.2)).sub
        (hf.mono inter_subset_left)
    have hLp : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    have hx₁ : x + h ∈ s := by
      simpa only [one_smul] using
        add_smul_mem_of_le hc hx hy hLp zero_le_one (by exact_mod_cast Nat.succ_pos j)
    have hy₀ : x + (j : ℝ) • h ∈ s :=
      add_smul_mem_of_le hc hx hy hLp (Nat.cast_nonneg j) (by exact_mod_cast Nat.le_succ j)
    have hy₁ : x + (j : ℝ) • h + h ∈ s := by
      simpa only [Nat.cast_succ, add_smul, one_smul, ← add_assoc] using hy
    have hbound : ∀ z ∈ t, ‖iteratedFDeriv ℝ j (fwdDiff h f) z‖ ≤ M * ‖h‖ := by
      intro z hz
      have hz₀ : z ∈ s := hz.1
      have hz₁ : z + h ∈ s := hz.2
      have hshift : ContDiffAt ℝ j (fun y ↦ f (y + h)) z :=
        ((hf.contDiffAt (hs.mem_nhds hz₁)).of_le (by simp)).comp z
          (contDiffAt_id.add contDiffAt_const)
      have hbase := (hf.contDiffAt (hs.mem_nhds hz₀)).of_le (by simp : (j : ℕ∞ω) ≤ ∞)
      change ‖iteratedFDeriv ℝ j (fun y ↦ f (y + h) - f y) z‖ ≤ M * ‖h‖
      rw [fun_iteratedFDeriv_sub_apply hshift hbase, iteratedFDeriv_comp_add_right]
      have hnorm : ∀ y ∈ s, ‖fderiv ℝ (iteratedFDeriv ℝ j f) y‖ ≤ M := by
        intro y hy
        rw [norm_fderiv_iteratedFDeriv]
        exact hM y hy
      simpa only [add_sub_cancel_left] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hf.contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)))
        hnorm hc hz₀ hz₁
    rw [Function.iterate_succ_apply, pow_succ, ← mul_assoc, mul_right_comm M]
    exact ih ht hct hft hbound ⟨hx, hx₁⟩ ⟨hy₀, hy₁⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
private theorem diff_le_of_lip {f : E → V} {M : ℝ} (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖)
    (h : E) (k : ℕ) (x : E) :
    ‖((fwdDiff h)^[k + 1] f) x‖ ≤ 2 ^ k * M * ‖h‖ := by
  induction k generalizing x with
  | zero => simpa [fwdDiff] using hM (x + h) x
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    calc
      _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (2 ^ k * M * ‖h‖) + (2 ^ k * M * ‖h‖) := add_le_add (ih _) (ih _)
      _ = _ := by rw [pow_succ]; ring

end Cone

end BoundaryLayers
