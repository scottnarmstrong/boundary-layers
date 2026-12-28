/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Calculus
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import all BoundaryLayers.Proofs.Regularity.Layer.Family

/-! Bounds for the operators of the quadratic lift equation in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer

variable {E Z C : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  {K : ℝ} {S : Set E}

@[expose] public def operatorBound {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Set E) (K : ℝ) (e : ℕ → ℕ) (f : E → X →L[ℂ] X) : Prop :=
  PowerBound S K e f

@[expose] public def bilinearBound {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Set E) (K : ℝ) (e : ℕ → ℕ) (f : E → X →L[ℂ] X →L[ℂ] X) : Prop :=
  PowerBound S K e f

local notation "U₀" => (Z →L[ℂ] C)
local notation "U₁" => (U₀ →L[ℂ] U₀)
local notation "U₂" => (U₀ →L[ℂ] U₁)

local instance : NormedAddCommGroup U₀ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℂ U₀ := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup U₁ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℂ U₁ := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup U₂ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℂ U₂ := ContinuousLinearMap.toNormedSpace

public theorem pb_lift_linear (et ed er : ℕ → ℕ)
    (hS : IsOpen S) (hK : 2 ≤ K)
    (T : E → C →L[ℂ] C) (D : E → Z →L[ℂ] Z) (ρ : E → ℂ)
    (ht : PowerBound S K et T) (hd : PowerBound S K ed D) (hr : PowerBound S K er ρ) :
    ∃ e', e' = (fun n => (∑ i ∈ Finset.range (n + 1), et i) +
        (∑ i ∈ Finset.range (n + 1), ((∑ k ∈ Finset.range (i + 1), er k) +
          (∑ k ∈ Finset.range (i + 1), ed k) + i)) + 1) ∧
      PowerBound S K e' (fun x =>
        compL ℂ Z C C (T x) - ρ x • (compL ℂ Z Z C).flip (D x)) := by
  refine ⟨eA et (eC er ed), rfl, ?_⟩
  have hT := pb_complex_map_one (compL ℂ Z C C) (norm_compL_le ℂ Z C C) hS ht
  have hF : ‖(compL ℂ Z Z C).flip‖ ≤ 1 := by rw [opNorm_flip]; exact norm_compL_le ℂ Z Z C
  have hD := pb_complex_map_one (compL ℂ Z Z C).flip hF hS hd
  have hx : PowerBound S K (eC er ed) (fun x => ρ x • (compL ℂ Z Z C).flip (D x)) :=
    pb_smul_complex (A := U₁) hS hK hr hD
  exact pb_sub hT hx hS hK

public theorem pb_lift_quadratic (ed er : ℕ → ℕ)
    (hS : IsOpen S) (hK : 2 ≤ K)
    (D : E → C →L[ℂ] Z) (ρ : E → ℂ)
    (hd : PowerBound S K ed D) (hr : PowerBound S K er ρ) :
    ∃ e', e' = (fun n => (∑ i ∈ Finset.range (n + 1), er i) +
          (∑ i ∈ Finset.range (n + 1), ed i) + n) ∧
      (@PowerBound E U₂ _ _ (ContinuousLinearMap.toNormedAddCommGroup (E := U₀) (F := U₁) (σ₁₂ :=
          RingHom.id ℂ)) (ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := U₀) (F := U₁) (σ₁₂ :=
          RingHom.id ℂ))) S K e' (fun x : E =>
        (ρ x • ((compL ℂ Z Z C).flip.comp (compL ℂ Z C Z (D x))).flip : U₂)) := by
  refine ⟨eC er ed, rfl, ?_⟩
  let F := (compL ℂ Z Z C).flip
  have hF : ‖F‖ ≤ 1 := by
    change ‖(compL ℂ Z Z C).flip‖ ≤ 1
    rw [opNorm_flip]
    exact norm_compL_le ℂ Z Z C
  let L := compL ℂ (Z →L[ℂ] C) (Z →L[ℂ] Z) ((Z →L[ℂ] C) →L[ℂ] (Z →L[ℂ] C)) F
  have hL : ‖L‖ ≤ 1 := by
    exact (le_opNorm _ F).trans
      ((mul_le_of_le_one_left (norm_nonneg F) (norm_compL_le ℂ _ _ _)).trans hF)
  have hD := pb_complex_map_one (compL ℂ Z C Z) (norm_compL_le ℂ Z C Z) hS hd
  have hDF := pb_complex_map_one L hL hS hD
  exact pb_smul_complex (A := U₂) hS hK hr (pb_flip_complex hS hDF)

end BoundaryLayers.SlowColumns
