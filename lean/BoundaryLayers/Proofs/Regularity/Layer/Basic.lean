/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Layer

/-! The normal block of a finite layer is invertible, and the operators are bounded by powers of `K`
(used for the energy graphs). -/

open ContinuousLinearMap

namespace BoundaryLayers.RegLayer

variable {U W G : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {o : LayerOps U W G} {K : ℝ}

omit [CompleteSpace U] [CompleteSpace W] [CompleteSpace G] in
public theorem norm_normal_le (h : o.IsLayer K) : ‖o.normal‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun w => by rw [h.normal_norm, one_mul]

omit [CompleteSpace U] [CompleteSpace W] [CompleteSpace G] in
public theorem norm_embed_le (h : o.IsLayer K) : ‖o.embed‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun w => by rw [h.embed_norm, one_mul]

omit [CompleteSpace U] in
public theorem norm_adjoint_normal_apply (h : o.IsLayer K) (g : G) :
    ‖adjoint o.normal g‖ ≤ ‖g‖ := by
  refine ((adjoint o.normal).le_opNorm g).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_normal_le h)

omit [CompleteSpace U] in
public theorem block_coercive (h : o.IsLayer K) (w : W) :
    K⁻¹ * ‖w‖ ^ 2 ≤ (inner ℂ w (o.block w)).re := by
  have := h.accretive (o.normal w)
  rw [h.normal_norm] at this
  simpa only [LayerOps.block, comp_apply, adjoint_inner_right] using this

omit [CompleteSpace U] in
public theorem norm_le_block (h : o.IsLayer K) (hK : 0 < K) (w : W) : ‖w‖ ≤ K * ‖o.block w‖ := by
  have h1 : K⁻¹ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖o.block w‖ :=
    (block_coercive h w).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  rcases (norm_nonneg w).eq_or_lt with hw | hw
  · rw [← hw]; positivity
  · rw [inv_mul_le_iff₀ hK, sq] at h1
    exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hw

omit [CompleteSpace U] in
public theorem exists_block_equiv [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 0 < K) :
    ∃ e : W ≃L[ℂ] W, (e : W →L[ℂ] W) = o.block := by
  have hinj : Function.Injective (o.block : W →ₗ[ℂ] W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have := norm_le_block h hK w
    rw [show o.block w = 0 from hw, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

omit [CompleteSpace U] in
public theorem isUnit_block [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 0 < K) :
    IsUnit o.block := by
  obtain ⟨e, he⟩ := exists_block_equiv h hK
  rw [← he]
  exact ⟨ContinuousLinearEquiv.toUnit e, rfl⟩

omit [CompleteSpace U] in
public theorem block_inverse [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 0 < K) (v : W) :
    o.block (inverse o.block v) = v := by
  obtain ⟨e, he⟩ := exists_block_equiv h hK
  rw [← he, inverse_equiv]
  exact e.apply_symm_apply v

omit [CompleteSpace U] in
public theorem norm_inverse_block [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 0 < K) :
    ‖inverse o.block‖ ≤ K :=
  opNorm_le_bound _ hK.le fun v => by
    simpa only [block_inverse h hK] using norm_le_block h hK (inverse o.block v)

end BoundaryLayers.RegLayer
