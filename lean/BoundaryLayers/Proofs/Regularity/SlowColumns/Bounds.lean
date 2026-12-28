/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Layer.Family
import Mathlib.Analysis.Normed.Operator.Prod
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Bounds for fixed coordinate maps in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set
open scoped ContDiff

variable {E E' X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Set E} {K : ℝ} {e : ℕ → ℕ}

public theorem pb_const_power {m : ℕ} (hK : 0 ≤ K) (c : X) (hc : ‖c‖ ≤ K ^ m) :
    PowerBound S K (fun _ => m) (fun _ => c) := by
  refine ⟨contDiffOn_const, fun j x _ => ?_⟩
  cases j with
  | zero => rwa [norm_iteratedFDeriv_zero]
  | succ i =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    exact pow_nonneg hK _

public theorem pb_comp_right (L : E' →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (hS : IsOpen S) {f : E → X} (hf : PowerBound S K e f) :
    PowerBound (L ⁻¹' S) K e (f ∘ L) := by
  refine ⟨hf.1.comp_continuousLinearMap L, fun j x hx => ?_⟩
  have hx' : L x ∈ S := hx
  have hpre : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf.1 hS.uniqueDiffOn hpre.uniqueDiffOn hx'
    (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hpre hx, iteratedFDerivWithin_of_isOpen j hS hx'] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
    simpa using pow_le_one₀ (n := j) (norm_nonneg L) hL
  exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hf.2 j (L x) hx')

public theorem pb_pair {e' : ℕ → ℕ} (hS : IsOpen S) (hK : 1 ≤ K)
    {f : E → X} {g : E → Y} (hf : PowerBound S K e f) (hg : PowerBound S K e' g) :
    PowerBound S K (fun j => max (e j) (e' j)) (fun x => (f x, g x)) := by
  refine ⟨hf.1.prodMk hg.1, fun j x hx => ?_⟩
  have hfa := hf.1.contDiffAt (hS.mem_nhds hx)
  have hga := hg.1.contDiffAt (hS.mem_nhds hx)
  rw [iteratedFDeriv_prodMk hfa hga (by simp), ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((hf.2 j x hx).trans (pow_le_pow_right₀ hK (le_max_left _ _)))
    ((hg.2 j x hx).trans (pow_le_pow_right₀ hK (le_max_right _ _)))

public theorem pb_prodCLM {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {e' : ℕ → ℕ} (hS : IsOpen S) (hK : 1 ≤ K)
    {f : E → A →L[ℂ] B} {g : E → A →L[ℂ] C}
    (hf : PowerBound S K e f) (hg : PowerBound S K e' g) :
    PowerBound S K (fun j => max (e j) (e' j)) (fun x => (f x).prod (g x)) := by
  let L := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℂ) (E := A) (F := B) (G := C) ℝ).toLinearIsometry.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (LinearIsometry.norm_map _ _).le
  exact RegLayer.pb_clm L hL hS (pb_pair hS hK hf hg)

public theorem pb_eval {e' : ℕ → ℕ} (hS : IsOpen S) (hK : 2 ≤ K)
    {f : E → X →L[ℝ] Y} {g : E → X} (hf : PowerBound S K e f) (hg : PowerBound S K e' g) :
    PowerBound S K (fun j => (∑ i ∈ Finset.range (j + 1), e i) +
      (∑ i ∈ Finset.range (j + 1), e' i) + j) (fun x => f x (g x)) := by
  let B := (ContinuousLinearMap.apply ℝ Y : X →L[ℝ] (X →L[ℝ] Y) →L[ℝ] Y).flip
  have hB : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound₂ B zero_le_one
    intro f x
    rw [one_mul]
    exact f.le_opNorm x
  exact RegLayer.pb_bilin B hB hf hg hS hK

end BoundaryLayers.SlowColumns
