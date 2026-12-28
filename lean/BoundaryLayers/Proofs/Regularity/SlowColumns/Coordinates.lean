/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole

/-! Coordinate projections for the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap

variable {σ V F U : Type} [Fintype σ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

public theorem adjoint_isometry {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (f : X →L[ℂ] Y) (hf : ∀ x, ‖f x‖ = ‖x‖) (x : X) :
    adjoint f (f x) = x := by
  let i : X →ₗᵢ[ℂ] Y := ⟨f.toLinearMap, hf⟩
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  exact i.inner_map_map y x

variable {slow : σ → V →L[ℂ] U} {fast : F →L[ℂ] U}

public theorem adjoint_slow_other (h : PoleSplit slow fast) {j k : σ} (hjk : j ≠ k) (v : V) :
    adjoint (slow j) (slow k v) = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right, inner_zero_right]
  exact h.slow_slow j k w v hjk

public theorem adjoint_slow_fast (h : PoleSplit slow fast) (j : σ) (f : F) :
    adjoint (slow j) (fast f) = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right, inner_zero_right]
  exact h.slow_fast j w f

public theorem adjoint_fast_slow (h : PoleSplit slow fast) (j : σ) (v : V) :
    adjoint fast (slow j v) = 0 := by
  apply ext_inner_left ℂ
  intro f
  rw [adjoint_inner_right, inner_zero_right]
  exact inner_eq_zero_symm.mp (h.slow_fast j v f)

omit [Fintype σ] in

omit [CompleteSpace V] in
public theorem diagonal_lower {ι : Type} [Fintype ι] {K : ℝ} (hK : 0 < K)
    (μ : ι → ℂ) (hμ : ∀ i, K⁻¹ ≤ ‖μ i‖) (x : ι → V) :
    ‖x‖ ≤ K * ‖fun i => μ i • x i‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (norm_nonneg _))).mpr
  intro i
  have hi : K⁻¹ * ‖x i‖ ≤ ‖(fun i => μ i • x i) i‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hμ i) (norm_nonneg _)
  have hb := mul_le_mul_of_nonneg_left (hi.trans (norm_le_pi_norm (fun k => μ k • x k) i)) hK.le
  rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hb

section Complement

variable [DecidableEq σ]

@[expose] public def slowRead (slow : σ → V →L[ℂ] U) (j : σ) :
    U →L[ℂ] ({k // k ≠ j} → V) :=
  pi fun k => adjoint (slow k.1)

@[expose] public def slowWrite (slow : σ → V →L[ℂ] U) (j : σ) :
    ({k // k ≠ j} → V) →L[ℂ] U :=
  ∑ k : {k // k ≠ j}, (slow k.1).comp (proj k)

public theorem slowRead_slowWrite (h : PoleSplit slow fast) (j : σ)
    (v : {k // k ≠ j} → V) : slowRead slow j (slowWrite slow j v) = v := by
  classical
  funext k
  change adjoint (slow k.1) ((slowWrite slow j) v) = v k
  simp only [slowWrite, sum_apply, comp_apply, proj_apply, map_sum]
  rw [Finset.sum_eq_single k]
  · exact adjoint_isometry _ (h.slow_norm _) _
  · intro k' _ hne
    exact adjoint_slow_other h (Ne.symm (fun he => hne (Subtype.ext he))) _
  · simp

omit [DecidableEq σ] in
public theorem slowRead_fast (h : PoleSplit slow fast) (j : σ) (v : F) :
    slowRead slow j (fast v) = 0 := by
  funext k
  exact adjoint_slow_fast h k.1 v

public theorem fastRead_slowWrite (h : PoleSplit slow fast) (j : σ)
    (v : {k // k ≠ j} → V) : adjoint fast (slowWrite slow j v) = 0 := by
  simp [slowWrite, sum_apply, map_sum, adjoint_fast_slow h]

public theorem chosenRead_slowWrite (h : PoleSplit slow fast) (j : σ)
    (v : {k // k ≠ j} → V) : adjoint (slow j) (slowWrite slow j v) = 0 := by
  simp only [slowWrite, sum_apply, comp_apply, proj_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ => adjoint_slow_other h k.property.symm _

public theorem slowWrite_slowRead_add (h : PoleSplit slow fast) (j : σ) (u : U) :
    slowWrite slow j (slowRead slow j u) + fast (adjoint fast u) =
      u - slow j (adjoint (slow j) u) := by
  have ht := h.total u
  have hsum : (∑ k : {k // k ≠ j}, slow k.1 (adjoint (slow k.1) u)) =
      ∑ k ∈ Finset.univ.erase j, slow k (adjoint (slow k) u) := by
    symm
    apply Finset.sum_subtype
    simp
  unfold slowWrite
  simp only [sum_apply, comp_apply, proj_apply, slowRead, pi_apply]
  rw [hsum]
  have he := Finset.sum_erase_add (s := Finset.univ)
    (f := fun k => slow k (adjoint (slow k) u)) (Finset.mem_univ j)
  rw [← he] at ht
  apply eq_sub_of_add_eq
  rw [add_right_comm]
  exact ht

public theorem norm_slowRead_le (h : PoleSplit slow fast) (j : σ) : ‖slowRead slow j‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  change ‖adjoint (slow k.1) u‖ ≤ ‖u‖
  have hs : ‖slow k.1‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [h.slow_norm, one_mul]
  refine ((adjoint (slow k.1)).le_opNorm u).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hs

public theorem norm_slowWrite_le (h : PoleSplit slow fast) (j : σ) :
    ‖slowWrite slow j‖ ≤ Fintype.card σ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  simp only [slowWrite, sum_apply, comp_apply, proj_apply]
  calc
    _ ≤ ∑ k : {k // k ≠ j}, ‖slow k.1 (v k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : {k // k ≠ j}, ‖v‖ := Finset.sum_le_sum fun k _ => by
      rw [h.slow_norm]
      exact norm_le_pi_norm _ _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end Complement

end BoundaryLayers.SlowColumns
