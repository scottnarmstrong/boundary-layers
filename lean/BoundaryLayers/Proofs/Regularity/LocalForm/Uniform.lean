/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.Composition

/-! Uniform derivative bounds for the coordinate changes in the local form. -/

open Set
open scoped ContDiff

namespace BoundaryLayers.LocalForm

variable {E A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth parameterized coordinate changes have uniform slow derivatives on a compact subset. -/
public theorem uniform_slice_jets {W K : Set (E × A)} (hW : IsOpen W) (hK : IsCompact K)
    (hKW : K ⊆ W) {f : E × A → F} (hf : ContDiffOn ℝ ∞ f W) :
    ∃ M : ℕ → ℝ, ∀ j z, z ∈ K →
      ‖iteratedFDeriv ℝ j (fun x => f (x, z.2)) z.1‖ ≤ M j := by
  classical
  have hbound (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ i ≤ j, ∀ z ∈ K, ‖iteratedFDeriv ℝ i f z‖ ≤ M := by
    have hb (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ‖iteratedFDeriv ℝ i f z‖ ≤ M := by
      obtain ⟨M, hM⟩ := hK.bddAbove_image
        ((ContinuousOn.continuousOn_iteratedFDeriv hf hW
          (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).norm.mono hKW)
      exact ⟨max M 0, le_max_right _ _, fun z hz =>
        (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩
    choose M hM hb using hb
    refine ⟨∑ i ∈ Finset.range (j + 1), M i, Finset.sum_nonneg (fun i _ => hM i), ?_⟩
    intro i hi z hz
    exact (hb i z hz).trans (Finset.single_le_sum (fun k _ => hM k)
      (Finset.mem_range.mpr (by omega)))
  choose M hM hbound using hbound
  refine ⟨fun j => j.factorial * M j, fun j z hz => ?_⟩
  let fz : E → E × A := fun x => (x, z.2)
  let U := fz ⁻¹' W
  have hfo : IsOpen U := hW.preimage (continuous_id.prodMk continuous_const)
  have hfs : ContDiffOn ℝ ∞ fz U := (contDiff_id.prodMk contDiff_const).contDiffOn
  have hzU : z.1 ∈ U := by simpa [U, fz] using hKW hz
  have hL : ‖ContinuousLinearMap.inl ℝ E A‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  have hB (i : ℕ) (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i fz z.1‖ ≤ (1 : ℝ) ^ i := by
    let L := ContinuousLinearMap.inl ℝ E A
    have he : fz = fun x => (0, z.2) + L x := by funext x; simp [fz, L]
    have hder : fderiv ℝ fz = fun _ => L := by
      funext x
      rw [he]
      exact (L.hasFDerivAt.const_add (0, z.2)).fderiv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [← norm_iteratedFDeriv_fderiv, hder]
    cases k with
    | zero => simpa [L] using hL
    | succ k => simp [iteratedFDeriv_succ_const]
  have he : f ∘ fz = (fun x => f (x, z.2)) := rfl
  rw [← he]
  simpa using Series.norm_iteratedFDeriv_comp_on hfo hW hf hfs (mapsTo_preimage _ _)
    hzU (j := j) (A := M j) (B := 1)
    (fun i hi => by simpa [fz] using hbound j i hi z hz)
    (fun i hi _ => hB i hi)

end BoundaryLayers.LocalForm
