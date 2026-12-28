/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole
public import BoundaryLayers.Proofs.Regularity.Layer.Energy

/-! The middle block in the slow-pair lemma. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap

variable {F U W G : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def fastLayer (o : LayerOps U W G) (f : F →L[ℂ] U) : LayerOps F W G where
  normal := o.normal
  tangent := o.tangent.comp f
  phase := (adjoint f).comp (o.phase.comp f)
  embed := o.embed.comp f
  coeff := o.coeff

variable {o : LayerOps U W G} {f : F →L[ℂ] U} {K : ℝ}

omit [CompleteSpace W] [CompleteSpace G] in
theorem fastLayer_isLayer (h : o.IsLayer K) (hf : ∀ v, ‖f v‖ = ‖v‖) :
    (fastLayer o f).IsLayer K := by
  have hfn : ‖f‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [hf, one_mul]
  have hadj : ‖adjoint f‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hfn
  have hop {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : U →L[ℂ] Y) :
      ‖T.comp f‖ ≤ ‖T‖ :=
    (opNorm_comp_le T f).trans (mul_le_of_le_one_right (norm_nonneg _) hfn)
  refine ⟨h.normal_norm, ?_, ?_, ?_, ?_, (hop _).trans h.tangent_le, h.coeff_le, h.accretive⟩
  · intro v
    exact (h.embed_norm (f v)).trans (hf v)
  · intro w v
    exact h.orthogonal w (f v)
  · intro v w
    change inner ℂ (adjoint f (o.phase (f v))) w = -inner ℂ v (adjoint f (o.phase (f w)))
    rw [adjoint_inner_left, adjoint_inner_right]
    exact h.skew (f v) (f w)
  · change ‖(adjoint f).comp (o.phase.comp f)‖ ≤ K
    calc
      _ ≤ ‖adjoint f‖ * ‖o.phase.comp f‖ := opNorm_comp_le _ _
      _ ≤ ‖o.phase.comp f‖ := mul_le_of_le_one_left (norm_nonneg _) hadj
      _ ≤ ‖o.phase‖ := hop _
      _ ≤ K := h.phase_le

omit [CompleteSpace W] [CompleteSpace G] in
theorem fastLayer_active (h : ∀ v, K⁻¹ * ‖v‖ ≤ ‖o.tangent (f v)‖) :
    (fastLayer o f).Active K := h

theorem fastLayer_generator (z : F × F) :
    (fastLayer o f).generator z =
      (adjoint f (o.generator (f z.1, f z.2)).1,
        adjoint f (o.generator (f z.1, f z.2)).2) := by
  have hs : (fastLayer o f).slope z = o.slope (f z.1, f z.2) := rfl
  have hq : (fastLayer o f).flux z = o.flux (f z.1, f z.2) := rfl
  apply Prod.ext
  · simp only [LayerOps.generator, prod_apply, add_apply, comp_apply, fastLayer,
      adjoint_comp, map_add]
    exact congrArg (fun w => adjoint f (o.phase (f z.1)) + adjoint f (adjoint o.embed w)) hs
  · simp only [LayerOps.generator, prod_apply, sub_apply, comp_apply, fastLayer,
      adjoint_comp, map_sub]
    exact congrArg (fun q => adjoint f (o.phase (f z.2)) - adjoint f (adjoint o.tangent q)) hq

end BoundaryLayers.SlowColumns
