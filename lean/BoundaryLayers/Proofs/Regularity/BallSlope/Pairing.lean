/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Layer.Energy
import all BoundaryLayers.Proofs.Regularity.Layer.Energy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Pairing decaying solutions at the same normal. -/

open ContinuousLinearMap Filter
open scoped Topology

namespace BoundaryLayers.BallSlope

variable {U W G : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem mixed_energy {o p : LayerOps U W G} {K J : ℝ}
    (ho : o.IsLayer K) (hp : p.IsLayer J) (hK : 0 < K) (hJ : 0 < J)
    (hn : p.normal = o.normal) (ht : p.tangent = o.tangent)
    (he : p.embed = o.embed) (ha : p.phase = o.phase) (hc : p.coeff = ContinuousLinearMap.adjoint o.coeff)
    (z : U × U) (w : U × U) :
    inner ℂ w.1 (o.generator z).2 + inner ℂ (p.generator w).1 z.2 -
      (inner ℂ w.2 (o.generator z).1 + inner ℂ (p.generator w).2 z.1) = 0 := by
  have hflux : inner ℂ (p.gradient w) (o.flux z) = inner ℂ (p.flux w) (o.gradient z) := by
    change inner ℂ (p.gradient w) (o.coeff (o.gradient z)) =
      inner ℂ (p.coeff (p.gradient w)) (o.gradient z)
    rw [hc, adjoint_inner_left]
  have hp1 : (p.generator w).1 = p.phase w.1 + ContinuousLinearMap.adjoint p.embed (p.slope w) := rfl
  have hp2 : (p.generator w).2 = p.phase w.2 - ContinuousLinearMap.adjoint p.tangent (p.flux w) := rfl
  have ho1 : (o.generator z).1 = o.phase z.1 + ContinuousLinearMap.adjoint o.embed (o.slope z) := rfl
  have ho2 : (o.generator z).2 = o.phase z.2 - ContinuousLinearMap.adjoint o.tangent (o.flux z) := rfl
  have hN := RegLayer.adjoint_normal_flux ho hK z
  have hN' := RegLayer.adjoint_normal_flux hp hJ w
  have hg : p.gradient w = o.tangent w.1 - o.normal (p.slope w) := by
    change p.tangent w.1 - p.normal (p.slope w) = _
    rw [ht, hn]
  rw [hg, show o.gradient z = o.tangent z.1 - o.normal (o.slope z) from rfl,
    inner_sub_left, inner_sub_right] at hflux
  rw [ho1, ho2, hp1, hp2, ha, ht, he, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, ho.skew w.1 z.2, ho.skew w.2 z.1,
    adjoint_inner_left, adjoint_inner_right, adjoint_inner_right, adjoint_inner_left,
    ← hN, ← he, ← hN', hn, adjoint_inner_left, adjoint_inner_right]
  linear_combination -hflux

/-- Same-normal reciprocity for decaying solutions. -/
public theorem mixed_flow {o p : LayerOps U W G} {K J : ℝ}
    (ho : o.IsLayer K) (hp : p.IsLayer J) (hK : 0 < K) (hJ : 0 < J)
    (hn : p.normal = o.normal) (ht : p.tangent = o.tangent)
    (he : p.embed = o.embed) (ha : p.phase = o.phase)
    (hc : p.coeff = ContinuousLinearMap.adjoint o.coeff)
    {z w : ℝ → U × U}
    (hz : ∀ t, HasDerivAt z (o.generator (z t)) t)
    (hw : ∀ t, HasDerivAt w (p.generator (w t)) t)
    (hzt : Tendsto z atTop (𝓝 0)) (hwt : Tendsto w atTop (𝓝 0)) :
    inner ℂ (w 0).1 (z 0).2 = inner ℂ (w 0).2 (z 0).1 := by
  let F := fun t => inner ℂ (w t).1 (z t).2 - inner ℂ (w t).2 (z t).1
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have hw₁ : HasDerivAt (fun s => (w s).1) (p.generator (w t)).1 t :=
      (ContinuousLinearMap.fst ℝ U U).hasFDerivAt.comp_hasDerivAt t (hw t)
    have hw₂ : HasDerivAt (fun s => (w s).2) (p.generator (w t)).2 t :=
      (ContinuousLinearMap.snd ℝ U U).hasFDerivAt.comp_hasDerivAt t (hw t)
    have hz₁ : HasDerivAt (fun s => (z s).1) (o.generator (z t)).1 t :=
      (ContinuousLinearMap.fst ℝ U U).hasFDerivAt.comp_hasDerivAt t (hz t)
    have hz₂ : HasDerivAt (fun s => (z s).2) (o.generator (z t)).2 t :=
      (ContinuousLinearMap.snd ℝ U U).hasFDerivAt.comp_hasDerivAt t (hz t)
    have h := HasDerivAt.sub (hw₁.inner ℂ hz₂) (hw₂.inner ℂ hz₁)
    rw [mixed_energy ho hp hK hJ hn ht he ha hc] at h
    exact h
  have hconst (t : ℝ) : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((continuous_fst.tendsto (0 : U × U)).comp hwt).inner (𝕜 := ℂ)
      ((continuous_snd.tendsto (0 : U × U)).comp hzt)
    have h' := ((continuous_snd.tendsto (0 : U × U)).comp hwt).inner (𝕜 := ℂ)
      ((continuous_fst.tendsto (0 : U × U)).comp hzt)
    have h := h.sub h'
    simpa only [F, Function.comp_apply, Prod.fst_zero, Prod.snd_zero, inner_zero_left, sub_self] using h
  have hzero := tendsto_nhds_unique (tendsto_const_nhds (x := F 0)) (hlim.congr hconst)
  exact sub_eq_zero.mp hzero

end BoundaryLayers.BallSlope
