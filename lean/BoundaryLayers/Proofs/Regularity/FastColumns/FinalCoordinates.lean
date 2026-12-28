/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.Frame
import all BoundaryLayers.Proofs.Regularity.GraphFamily.Main

/-! Extracting the potential and flux coordinates of a normalized lift. -/

noncomputable section

open ContinuousLinearMap Set

namespace BoundaryLayers.FastColumns

variable {E F U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

public theorem extract_coordinates {S : Set E} (hS : IsOpen S) {K : ℝ} (hK : 2 ≤ K)
    {e : ℕ → ℕ} {fast : F →L[ℂ] U} (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (L : E → F →L[ℂ] U × U) (hL : PowerBound S K e L)
    (hp : ∀ x ∈ S, ∀ f, ContinuousLinearMap.adjoint fast (L x f).1 = f) :
    ∃ (P H : E → F →L[ℂ] U) (X : E → F →L[ℂ] F),
      PowerBound S K (fun j => e j + 1) P ∧ PowerBound S K (fun j => e j + 1) H ∧
      PowerBound S K (fun j => e j + 1) X ∧
      (∀ x ∈ S, ∀ f, ContinuousLinearMap.adjoint fast (P x f) = 0 ∧ ContinuousLinearMap.adjoint fast (H x f) = 0) ∧
      (∀ x ∈ S, ∀ f, L x f = (fast f + P x f, fast (X x f) + H x f)) ∧
      (∀ x y, L x = L y → P x = P y ∧ H x = H y ∧ X x = X y) := by
  let p := (slowKernel fast).subtypeL.comp (slowProjection fast hf)
  let p₁ := p.comp (fst ℂ U U)
  let p₂ := p.comp (snd ℂ U U)
  let p₃ := (ContinuousLinearMap.adjoint fast).comp (snd ℂ U U)
  let P := fun x => p₁.comp (L x)
  let H := fun x => p₂.comp (L x)
  let X := fun x => p₃.comp (L x)
  have hK₀ : 0 ≤ K := by linarith
  have h₁ : ‖p₁‖ ≤ K := by
    apply opNorm_le_bound _ hK₀
    intro z
    change ‖(slowProjection fast hf z.1 : U)‖ ≤ _
    exact ((slowProjection fast hf).le_of_opNorm_le (slowProjection_norm fast hf) z.1).trans
      (mul_le_mul hK (_root_.norm_fst_le z) (norm_nonneg _) hK₀)
  have h₂ : ‖p₂‖ ≤ K := by
    apply opNorm_le_bound _ hK₀
    intro z
    change ‖(slowProjection fast hf z.2 : U)‖ ≤ _
    exact ((slowProjection fast hf).le_of_opNorm_le (slowProjection_norm fast hf) z.2).trans
      (mul_le_mul hK (_root_.norm_snd_le z) (norm_nonneg _) hK₀)
  have h₃ : ‖p₃‖ ≤ K := by
    have h : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by rw [hf, one_mul]
    have h' : ‖ContinuousLinearMap.adjoint fast‖ ≤ 1 := by simpa using h
    apply opNorm_le_bound _ hK₀
    intro z
    change ‖ContinuousLinearMap.adjoint fast z.2‖ ≤ _
    exact ((ContinuousLinearMap.adjoint fast).le_of_opNorm_le h' z.2).trans (mul_le_mul (by linarith)
      (_root_.norm_snd_le z) (norm_nonneg _) hK₀)
  have transfer {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      (p : U × U →L[ℂ] Y) (hn : ‖p‖ ≤ K) :
      PowerBound S K (fun j => e j + 1) (fun x => p.comp (L x)) := by
    apply RegGraphFamily.map_powerBound hS hL (((compL ℂ F (U × U) Y) p).restrictScalars ℝ)
      (n := 1) _ hK₀
    intro c
    change ‖p.comp c‖ ≤ K ^ 1 * ‖c‖
    rw [pow_one]
    exact (opNorm_comp_le p c).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  refine ⟨P, H, X, transfer _ h₁, transfer _ h₂, transfer _ h₃,
    fun x _ f => ⟨(slowProjection fast hf (L x f).1).property,
      (slowProjection fast hf (L x f).2).property⟩, ?_, ?_⟩
  · intro x hx f
    apply Prod.ext
    · change (L x f).1 = fast f + ((L x f).1 - fast (ContinuousLinearMap.adjoint fast (L x f).1))
      rw [hp x hx f]
      abel
    · change (L x f).2 = fast (ContinuousLinearMap.adjoint fast (L x f).2) +
        ((L x f).2 - fast (ContinuousLinearMap.adjoint fast (L x f).2))
      abel
  · intro x y h
    simp [P, H, X, h]

end BoundaryLayers.FastColumns
