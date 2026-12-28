/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole

/-! The fast compression of the generator at the pole. -/

noncomputable section

open ContinuousLinearMap Set

namespace BoundaryLayers.FastColumns

variable {σ E V F U W G : Type*} [Fintype σ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

@[expose] public def compress (fast : F →L[ℂ] U) (o : LayerOps U W G) : LayerOps F W G where
  normal := o.normal
  tangent := o.tangent.comp fast
  phase := (adjoint fast).comp (o.phase.comp fast)
  embed := o.embed.comp fast
  coeff := o.coeff

omit [CompleteSpace W] [CompleteSpace G] in
public theorem compress_isLayer {fast : F →L[ℂ] U} {o : LayerOps U W G} {K : ℝ}
    (h : o.IsLayer K) (hf : ∀ f, ‖fast f‖ = ‖f‖) : (compress fast o).IsLayer K := by
  have hK := (norm_nonneg _).trans h.phase_le
  have hp := h.phase_le
  have ht := h.tangent_le
  have hf₁ : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by rw [hf, one_mul]
  have ha₁ : ‖adjoint fast‖ ≤ 1 := by simpa using hf₁
  refine ⟨h.normal_norm, ?_, ?_, ?_, ?_, ?_, h.coeff_le, h.accretive⟩
  · intro f
    change ‖o.embed (fast f)‖ = ‖f‖
    rw [h.embed_norm, hf]
  · exact fun w f => h.orthogonal w (fast f)
  · intro f g
    change inner ℂ (adjoint fast (o.phase (fast f))) g =
      -inner ℂ f (adjoint fast (o.phase (fast g)))
    rw [adjoint_inner_left, adjoint_inner_right, h.skew]
  · calc
      ‖(compress fast o).phase‖ ≤ ‖adjoint fast‖ * (‖o.phase‖ * ‖fast‖) :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (K * 1) := by gcongr
      _ = K := by simp
  · calc
      ‖(compress fast o).tangent‖ ≤ ‖o.tangent‖ * ‖fast‖ := opNorm_comp_le _ _
      _ ≤ K * 1 := by gcongr
      _ = K := mul_one _

public theorem fast_adjoint_apply {fast : F →L[ℂ] U} (hf : ∀ f, ‖fast f‖ = ‖f‖) (f : F) :
    adjoint fast (fast f) = f := by
  have h := fast.norm_map_iff_adjoint_comp_self.mp hf
  exact congrArg (fun A : F →L[ℂ] F => A f) h

omit [CompleteSpace W] [CompleteSpace G] in
public theorem tangent_slow_kernel {slow : σ → V →L[ℂ] U} {fast : F →L[ℂ] U}
    {o : LayerOps U W G} (hs : PoleSplit slow fast)
    (ht : ∀ j v, o.tangent (slow j v) = 0) {u : U} (hu : adjoint fast u = 0) :
    o.tangent u = 0 := by
  have h := congrArg o.tangent (hs.total u)
  simpa [hu, ht] using h.symm

omit [CompleteSpace W] [CompleteSpace G] in
public theorem fast_phase_mem {slow : σ → V →L[ℂ] U} {fast : F →L[ℂ] U}
    {o : LayerOps U W G} (hs : PoleSplit slow fast)
    (hp : ∀ j v f, inner ℂ (slow j v) (o.phase (fast f)) = 0) (f : F) :
    fast (adjoint fast (o.phase (fast f))) = o.phase (fast f) := by
  have hadj (j : σ) : adjoint (slow j) (o.phase (fast f)) = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right, adjoint_inner_right, hp]
  simpa [hadj] using hs.total (o.phase (fast f))

omit [CompleteSpace W] [CompleteSpace G] in
public theorem slow_phase_mem {fast : F →L[ℂ] U} {o : LayerOps U W G} {K : ℝ}
    (h : o.IsLayer K)
    (hp : ∀ f, fast (adjoint fast (o.phase (fast f))) = o.phase (fast f))
    {u : U} (hu : adjoint fast u = 0) : adjoint fast (o.phase u) = 0 := by
  apply ext_inner_left ℂ
  intro f
  rw [inner_zero_right, adjoint_inner_right]
  calc
    _ = -inner ℂ (o.phase (fast f)) u := by rw [h.skew, neg_neg]
    _ = 0 := by rw [← hp f, ← adjoint_inner_right, hu, inner_zero_right, neg_zero]

public theorem compress_generator {fast : F →L[ℂ] U} {o : LayerOps U W G}
    (f h : F) :
    (compress fast o).generator (f, h) =
      (adjoint fast (o.generator (fast f, fast h)).1,
        adjoint fast (o.generator (fast f, fast h)).2) := by
  ext
  · simp [LayerOps.generator, LayerOps.slope, LayerOps.block, compress, adjoint_comp]
  · simp [LayerOps.generator, LayerOps.flux, LayerOps.gradient, LayerOps.slope, LayerOps.block,
      compress, adjoint_comp]

public theorem generator_slow_potential {o : LayerOps U W G}
    {u : U} (hu : o.tangent u = 0) : o.generator (u, 0) = (o.phase u, 0) := by
  simp [LayerOps.generator, LayerOps.flux, LayerOps.gradient, LayerOps.slope, hu]

public theorem slow_flux_generator {o : LayerOps U W G} {v : U}
    (hv : o.tangent v = 0) (z : U × U) :
    inner ℂ v (o.generator z).2 = inner ℂ v (o.phase z.2) := by
  simp [LayerOps.generator, inner_sub_right, adjoint_inner_right, hv]

end BoundaryLayers.FastColumns
