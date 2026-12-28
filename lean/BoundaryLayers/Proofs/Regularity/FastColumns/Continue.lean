/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.GraphEquation
import all BoundaryLayers.Proofs.Regularity.FastColumns.GraphEquation
import all BoundaryLayers.Proofs.Regularity.GraphFamily.Main
import all BoundaryLayers.Proofs.Regularity.Layer.Family
public import BoundaryLayers.Proofs.Regularity.FastColumns.Sylvester
import BoundaryLayers.Proofs.Regularity.Continuation.Main

/-! Local quantitative continuation in centered graph coordinates. -/

noncomputable section

open ContinuousLinearMap Set

namespace BoundaryLayers.FastColumns

local instance quadraticSpace {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    NormedAddCommGroup ((F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y)) := by
  let Z := F →L[ℂ] Y
  let W := Z →L[ℝ] Z
  let z1 : NormedAddCommGroup Z := inferInstance
  let z2 : NormedSpace ℝ Z := inferInstance
  let w1 : NormedAddCommGroup W := inferInstance
  let w2 : NormedSpace ℝ W := inferInstance
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ Z W z1 w1
    inferInstance inferInstance z2 w2 (RingHom.id ℝ) inferInstance

local instance quadraticScalar {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    NormedSpace ℝ ((F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y)) := by
  let Z := F →L[ℂ] Y
  let W := Z →L[ℝ] Z
  let z1 : SeminormedAddCommGroup Z := inferInstance
  let z2 : NormedSpace ℝ Z := inferInstance
  let w1 : SeminormedAddCommGroup W := inferInstance
  let w2 : NormedSpace ℝ W := inferInstance
  exact ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (E := Z) (F := W) (σ₁₂ := RingHom.id ℝ)

private theorem continue_zero_graph (e : ℕ → ℕ) :
    ∃ (b : ℕ) (e' : ℕ → ℕ),
      ∀ (E F Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
      (K : ℝ) (x₀ : E) (B : E → F →L[ℂ] F) (C : E → Y →L[ℂ] F)
      (D : E → F →L[ℂ] Y) (T : E → Y →L[ℂ] Y)
      (J : (F →L[ℂ] Y) →L[ℂ] (F →L[ℂ] Y)),
        2 ≤ K →
        PowerBound (Metric.ball x₀ (K ^ e 0)⁻¹) K e D →
        PowerBound (Metric.ball x₀ (K ^ e 0)⁻¹) K e (fun x => linearCoeff (B x) (T x)) →
        PowerBound (Metric.ball x₀ (K ^ e 0)⁻¹) K e (fun x => quadraticCoeff (C x)) →
        D x₀ = 0 → ‖J‖ ≤ K ^ e 0 →
        (∀ Z, sylvester (T x₀) (B x₀) (J Z) = Z) →
        (∀ Z, J (sylvester (T x₀) (B x₀) Z) = Z) →
        ∃ X : E → F →L[ℂ] Y, X x₀ = 0 ∧ PowerBound (Metric.ball x₀ (K ^ b)⁻¹) K e' X ∧
          ∀ x ∈ Metric.ball x₀ (K ^ b)⁻¹, D x + (T x).comp (X x) = (X x).comp (B x + (C x).comp (X x)) := by
  obtain ⟨b, e', cont⟩ := RegContinuation.proof e
  refine ⟨b, e', ?_⟩
  intro E F Y _ _ _ _ _ _ _ _ _ K x₀ B C D T J hK hD hlin hquad hz hJ hright hleft
  let Z := F →L[ℂ] Y
  let : FiniteDimensional ℝ Z := FiniteDimensional.trans ℝ ℂ Z
  let p := fun x => D x
  let q := fun x => linearCoeff (B x) (T x)
  let r := fun x => quadraticCoeff (C x)
  have h₀ : p x₀ + q x₀ 0 + r x₀ 0 0 = 0 := by simp [p, hz]
  have hr w : q x₀ ((J.restrictScalars ℝ) w) +
      r x₀ ((J.restrictScalars ℝ) w) 0 + r x₀ 0 ((J.restrictScalars ℝ) w) = w := by
    simpa only [map_zero, zero_apply, add_zero] using (show q x₀ ((J.restrictScalars ℝ) w) = w from hright w)
  have hl w : (J.restrictScalars ℝ) (q x₀ w + r x₀ w 0 + r x₀ 0 w) = w := by
    simpa only [map_zero, zero_apply, add_zero] using (show (J.restrictScalars ℝ) (q x₀ w) = w from hleft w)
  obtain ⟨X, hX, hb, he⟩ := cont E Z Z K x₀ p q r 0 (J.restrictScalars ℝ) hK
    hD hlin hquad (by rw [norm_zero]; positivity)
    (by rw [norm_restrictScalars]; exact hJ) h₀ hr hl
  exact ⟨X, hX, hb, fun x hx => (graph_equation_iff (B x) (C x) (D x) (T x) (X x)).mp (he x hx)⟩

section Coefficients

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {S : Set E} {K : ℝ} {e : ℕ → ℕ}

private theorem linearT_powerBound (hS : IsOpen S) (hK : 0 ≤ K)
    {T : E → Y →L[ℂ] Y} (hT : PowerBound S K e T) :
    PowerBound S K (fun j => e j + 0) (fun x => linearCoeffT (F := F) (T x)) := by
  apply RegGraphFamily.map_powerBound (W := (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y))
    hS hT linearCoeffT (n := 0) _ hK
  intro A
  rw [pow_zero, one_mul]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro Z
  exact opNorm_comp_le A Z

private theorem linearB_powerBound (hS : IsOpen S) (hK : 0 ≤ K)
    {B : E → F →L[ℂ] F} (hB : PowerBound S K e B) :
    PowerBound S K (fun j => e j + 0) (fun x => linearCoeffB (Y := Y) (B x)) := by
  apply RegGraphFamily.map_powerBound (W := (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y))
    hS hB linearCoeffB (n := 0) _ hK
  intro A
  rw [pow_zero, one_mul]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro Z
  change ‖Z.comp A‖ ≤ ‖A‖ * ‖Z‖
  rw [mul_comm]
  exact opNorm_comp_le Z A

private theorem quad_powerBound (hS : IsOpen S) (hK : 0 ≤ K)
    {C : E → Y →L[ℂ] F} (hC : PowerBound S K e C) :
    PowerBound S K (fun j => e j + 0) (fun x => quadraticCoeff (C x)) := by
  apply RegGraphFamily.map_powerBound
    (W := (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y) →L[ℝ] (F →L[ℂ] Y)) hS hC quadraticCoeffMap (n := 0) _ hK
  intro A
  rw [pow_zero, one_mul]
  exact norm_quadraticCoeffMap_apply A

private theorem coeff_powerBound (hS : IsOpen S) (hK : 2 ≤ K)
    {B : E → F →L[ℂ] F} {C : E → Y →L[ℂ] F} {T : E → Y →L[ℂ] Y}
    (hB : PowerBound S K e B) (hC : PowerBound S K e C) (hT : PowerBound S K e T) :
    PowerBound S K (RegLayer.eA (fun j => e j + 0) (fun j => e j + 0))
        (fun x => linearCoeff (B x) (T x)) ∧
      PowerBound S K (fun j => e j + 0) (fun x => quadraticCoeff (C x)) := by
  have hK₀ : 0 ≤ K := by linarith
  refine ⟨?_, quad_powerBound hS hK₀ hC⟩
  simp only [linearCoeff_eq]
  exact RegLayer.pb_sub (linearT_powerBound hS hK₀ hT) (linearB_powerBound hS hK₀ hB) hS hK

private theorem coeff_powerBound_restrict (hS : IsOpen S) (hK : 2 ≤ K)
    {B : E → F →L[ℂ] F} {C : E → Y →L[ℂ] F} {T : E → Y →L[ℂ] Y}
    (hB : PowerBound S K e B) (hC : PowerBound S K e C) (hT : PowerBound S K e T)
    {S' : Set E} (hsub : S' ⊆ S) {a : ℕ → ℕ}
    (ha : ∀ j, RegLayer.eA (fun i => e i + 0) (fun i => e i + 0) j ≤ a j)
    (hb : ∀ j, e j + 0 ≤ a j) :
    PowerBound S' K a (fun x => linearCoeff (B x) (T x)) ∧
      PowerBound S' K a (fun x => quadraticCoeff (C x)) := by
  obtain ⟨h₁, h₂⟩ := coeff_powerBound hS hK hB hC hT
  have hk : 1 ≤ K := by linarith
  exact ⟨RegGraphFamily.enlarge_powerBound h₁ hk hsub ha,
    RegGraphFamily.enlarge_powerBound h₂ hk hsub hb⟩

end Coefficients

end BoundaryLayers.FastColumns
