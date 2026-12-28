/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Bounds
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Operator-valued bounds used in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap
open scoped ContDiff

variable {E A B C : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  {S : Set E} {K : ℝ} {e e' : ℕ → ℕ}

public theorem pb_smul_complex (hS : IsOpen S) (hK : 2 ≤ K)
    {f : E → ℂ} {g : E → A} (hf : PowerBound S K e f) (hg : PowerBound S K e' g) :
    PowerBound S K (fun j => (∑ i ∈ Finset.range (j + 1), e i) +
      (∑ i ∈ Finset.range (j + 1), e' i) + j) (fun x => f x • g x) := by
  let L := lsmul ℝ ℂ (E := A)
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound₂ L zero_le_one
    intro z a
    rw [one_mul]
    exact norm_smul_le z a
  exact RegLayer.pb_bilin L hL hf hg hS hK

public theorem pb_restrict (hS : IsOpen S) {f : E → A →L[ℂ] B} (hf : PowerBound S K e f) :
    PowerBound S K e (fun x => (f x).restrictScalars ℝ) := by
  let L := (restrictScalarsIsometry ℂ A B ℝ ℝ).toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (LinearIsometry.norm_map _ _).le
  exact RegLayer.pb_clm L hL hS hf

public theorem pb_isometry {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →ₗᵢ[ℝ] Y)
    (hS : IsOpen S) {f : E → X} (hf : PowerBound S K e f) :
    PowerBound S K e (fun x => L (f x)) := by
  apply RegLayer.pb_clm L.toContinuousLinearMap _ hS hf
  exact opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact (L.norm_map v).le

public theorem pb_bilinear_restrict (hS : IsOpen S)
    {f : E → A →L[ℂ] B →L[ℂ] C} (hf : PowerBound S K e f) :
    PowerBound S K e (fun x => (f x).bilinearRestrictScalars ℝ) := by
  let L : (A →L[ℂ] B →L[ℂ] C) →ₗᵢ[ℝ] (A →L[ℝ] B →L[ℝ] C) :=
    ⟨{ toFun := bilinearRestrictScalars ℝ
       map_add' := fun u v => ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => rfl
       map_smul' := fun r v => ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => rfl },
      norm_bilinearRestrictScalars⟩
  exact pb_isometry (X := A →L[ℂ] B →L[ℂ] C) (Y := A →L[ℝ] B →L[ℝ] C) L hS hf

public theorem pb_flip_complex (hS : IsOpen S)
    {f : E → A →L[ℂ] B →L[ℂ] C} (hf : PowerBound S K e f) :
    PowerBound S K e (fun x => (f x).flip) := by
  let L : (A →L[ℂ] B →L[ℂ] C) →ₗᵢ[ℝ] (B →L[ℂ] A →L[ℂ] C) :=
    ⟨(flipₗᵢ ℂ A B C).toLinearEquiv.toLinearMap.restrictScalars ℝ, opNorm_flip⟩
  exact pb_isometry (X := A →L[ℂ] B →L[ℂ] C) (Y := B →L[ℂ] A →L[ℂ] C) L hS hf

public theorem pb_linear_coordinate (L : E →L[ℝ] A) (hL : ‖L‖ ≤ 1)
    (h : ∀ x ∈ S, ‖L x‖ ≤ 1) : PowerBound S K (fun _ => 0) L := by
  refine ⟨L.contDiff.contDiffOn, fun n x hx => ?_⟩
  rw [pow_zero]
  rcases n with _ | _ | n
  · rw [norm_iteratedFDeriv_zero]; exact h x hx
  · change ‖iteratedFDeriv ℝ 1 L x‖ ≤ 1
    simpa only [norm_iteratedFDeriv_one, L.fderiv] using hL
  · rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply, L.fderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),
      Pi.zero_apply, LinearIsometryEquiv.norm_map]
    rw [ContinuousMultilinearMap.opNorm_zero]
    norm_num

public theorem pb_eval_complex (hS : IsOpen S) (hK : 2 ≤ K)
    {f : E → A →L[ℂ] B} {g : E → A} (hf : PowerBound S K e f) (hg : PowerBound S K e' g) :
    PowerBound S K (fun j => (∑ i ∈ Finset.range (j + 1), e i) +
      (∑ i ∈ Finset.range (j + 1), e' i) + j) (fun x => f x (g x)) :=
  pb_eval hS hK (pb_restrict hS hf) hg

public theorem pb_complex_map_one (L : A →L[ℂ] B) (hL : ‖L‖ ≤ 1)
    (hS : IsOpen S) {f : E → A} (hf : PowerBound S K e f) :
    PowerBound S K e (fun x => L (f x)) :=
  RegLayer.pb_clm (L.restrictScalars ℝ) hL hS hf

end BoundaryLayers.SlowColumns
