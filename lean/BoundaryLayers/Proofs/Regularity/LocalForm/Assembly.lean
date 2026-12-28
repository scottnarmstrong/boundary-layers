/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Spaces
public import BoundaryLayers.Proofs.Regularity.Series.SmoothSum

/-! Summation of the smooth terms and estimates in the local form. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ} {I W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Summing a smooth remainder and a family of smooth terms preserves the derivative bounds. -/
public theorem smooth_remainder {F : Point D → W} {R : I → Point D → W}
    {a : ℕ → ℝ} {b : ℕ → I → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFa : ∀ j x, ‖iteratedFDeriv ℝ j F x‖ ≤ a j)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hb : ∀ j, Summable (b j))
    (hRb : ∀ j i x, ‖iteratedFDeriv ℝ j (R i) x‖ ≤ b j i) :
    ContDiff ℝ ∞ (fun x => F x + ∑' i, R i x) ∧
      ∀ j x, ‖iteratedFDeriv ℝ j (fun y => F y + ∑' i, R i y) x‖ ≤ a j + ∑' i, b j i := by
  have hs := Series.smooth_sum_on (U := univ) isOpen_univ
    (fun i => (hR i).contDiffOn) hb (fun j i x _ => hRb j i x)
  have hs' := contDiffOn_univ.mp hs.1
  refine ⟨hF.add hs', fun j x => ?_⟩
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  rw [fun_iteratedFDeriv_add_apply (hF.contDiffAt.of_le hj) (hs'.contDiffAt.of_le hj),
    hs.2 j x (mem_univ _)]
  have ht : ‖∑' i, iteratedFDeriv ℝ j (R i) x‖ ≤ ∑' i, b j i :=
    tsum_of_norm_bounded (hb j).hasSum (fun i => hRb j i x)
  exact (norm_add_le _ _).trans (add_le_add (hFa j x) ht)

/-- Assemble a cone series once each mode has been decomposed into its localized terms. -/
public theorem assemble_cone_series {T : Set I} {a : T → Point D}
    (ha : Function.Injective a) {L : ℝ} {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j)
    {w : I → ℝ} (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    {P F : Point D → W} {S R : I → Point D → W} {B : T → ℝ × Point D → W}
    (hP : ContDiff ℝ ∞ P) (hPb : ∀ j x, ‖iteratedFDeriv ℝ j P x‖ ≤ A j)
    (hPs : ∀ x, L ≤ ‖x‖ → P x = 0)
    (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (hRb : ∀ j i x, ‖iteratedFDeriv ℝ j (R i) x‖ ≤ A j * w i)
    (hRs : ∀ i x, L ≤ ‖x‖ → R i x = 0)
    (hB : ∀ i : T, ConeProfile (fun j => A j * w i.1) (B i))
    (hS : ∀ x, HasSum (fun i => S i x) (F x - P x))
    (hEq₁ : ∀ (i : T) x, S i.1 x - R i.1 x = cone (a i) (B i) x)
    (hEq₂ : ∀ i ∉ T, ∀ x, S i x = R i x) :
    ConeSeries L (fun j => (1 + ∑' i, w i) * A j) a (fun (i : T) j => A j * w i.1)
      (fun x => P x + ∑' i, R i x) B F := by
  have hwT : Summable (fun i : T => w i.1) := hw.comp_injective Subtype.val_injective
  have hs := smooth_remainder hP hPb hR (fun j => hw.mul_left (A j)) hRb
  refine ⟨hs.1, ?_, ?_, ha, hB, fun j => hwT.mul_left _, ?_, ?_⟩
  · intro j x
    convert hs.2 j x using 1
    rw [tsum_mul_left]
    ring
  · intro x hx
    simp [hPs x hx, hRs _ x hx]
  · intro j
    rw [tsum_mul_left]
    have hle : ∑' i : T, w i.1 ≤ ∑' i, w i := hw.tsum_subtype_le w T hw0
    have h := mul_le_mul_of_nonneg_left hle (hA j)
    linarith [hA j]
  · intro x
    have hr : Summable (fun i => R i x) := (hw.mul_left (A 0)).of_norm_bounded
      (fun i => by simpa [norm_iteratedFDeriv_zero] using hRb 0 i x)
    have hd := (hS x).sub hr.hasSum
    have hds := hd.summable.comp_injective (Subtype.val_injective (p := fun i => i ∈ T))
    have ht : ∑' i : T, (S i.1 x - R i.1 x) = F x - (P x + ∑' i, R i x) := by
      change (∑' i : T, (fun k => S k x - R k x) i.1) = _
      rw [tsum_subtype T (fun i => S i x - R i x), ← sub_sub, ← hd.tsum_eq]
      apply tsum_congr
      intro i
      by_cases hi : i ∈ T
      · simp [hi]
      · simp [hi, hEq₂ i hi x]
    exact (ht ▸ hds.hasSum).congr_fun (fun i => (hEq₁ i x).symm)

end BoundaryLayers.LocalForm
