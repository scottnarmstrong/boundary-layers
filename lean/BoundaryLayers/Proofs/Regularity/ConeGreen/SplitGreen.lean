/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Combination of the fast and free terms in the Dirichlet Green derivative. -/

open MeasureTheory Set

namespace BoundaryLayers.ConeGreen

variable {U W G : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Swapping the two layers conjugates the depth integrand. -/
public theorem mixedIntegrand_swap (o p : LayerOps U W G) (B : W →L[ℂ] G) (z w : U × U) :
    star (mixedIntegrand p o B w z) = mixedIntegrand o p B z w := by
  rw [mixedIntegrand, star_add, mixedIntegrand]
  have h₁ := inner_conj_symm (𝕜 := ℂ) (p.flux w) (B (fixedDepth o z))
  have h₂ := inner_conj_symm (𝕜 := ℂ) (B (fixedDepth p w)) (o.flux z)
  change star (inner ℂ (B (fixedDepth o z)) (p.flux w)) = _ at h₁
  change star (inner ℂ (o.flux z) (B (fixedDepth p w))) = _ at h₂
  rw [h₁, h₂, add_comm]

private theorem mixedIntegrand_add_left (o p : LayerOps U W G) (B : W →L[ℂ] G)
    (z z' w : U × U) :
    mixedIntegrand o p B (z + z') w = mixedIntegrand o p B z w + mixedIntegrand o p B z' w := by
  change inner ℂ (B (fixedDepthMap p w)) (o.flux (z + z')) +
    inner ℂ (p.flux w) (B (fixedDepthMap o (z + z'))) = _
  simp only [map_add, inner_add_right]
  change _ = inner ℂ (B (fixedDepthMap p w)) (o.flux z) +
    inner ℂ (p.flux w) (B (fixedDepthMap o z)) +
    (inner ℂ (B (fixedDepthMap p w)) (o.flux z') + inner ℂ (p.flux w) (B (fixedDepthMap o z')))
  abel

/-- The two mixed terms from the Dirichlet splitting give the Green form of the full pole layers.
The interaction of the two free waves vanishes because their fluxes vanish. -/
public theorem dirichlet_green_add_free (o p : LayerOps U W G) (B : W →L[ℂ] G)
    (z zc w wc : ℝ → U × U) (hz : ∀ t, o.flux (zc t) = 0) (hw : ∀ t, p.flux (wc t) = 0)
    (hi : IntegrableOn (fun t => mixedIntegrand o p B (z t) (w t + wc t)) (Ioi 0))
    (hi' : IntegrableOn (fun t => mixedIntegrand o p B (zc t) (w t)) (Ioi 0)) :
    (-∫ t in Ioi (0 : ℝ), mixedIntegrand o p B (z t) (w t + wc t)) +
      star (-∫ t in Ioi (0 : ℝ), mixedIntegrand p o B (w t) (zc t)) =
    -∫ t in Ioi (0 : ℝ), mixedIntegrand o p B (z t + zc t) (w t + wc t) := by
  have heq (t : ℝ) : mixedIntegrand o p B (z t + zc t) (w t + wc t) =
      mixedIntegrand o p B (z t) (w t + wc t) + mixedIntegrand o p B (zc t) (w t) := by
    rw [mixedIntegrand_add_left]
    congr 1
    change inner ℂ (B (fixedDepthMap p (w t + wc t))) (o.flux (zc t)) +
      inner ℂ (p.flux (w t + wc t)) (B (fixedDepthMap o (zc t))) =
      inner ℂ (B (fixedDepthMap p (w t))) (o.flux (zc t)) +
        inner ℂ (p.flux (w t)) (B (fixedDepthMap o (zc t)))
    rw [hz t, (p.flux).map_add, hw t, add_zero, inner_zero_right, inner_zero_right]
  have hConj : star (∫ t in Ioi (0 : ℝ), mixedIntegrand p o B (w t) (zc t)) =
      ∫ t in Ioi (0 : ℝ), mixedIntegrand o p B (zc t) (w t) := by
    change (starRingEnd ℂ) (∫ t in Ioi (0 : ℝ), mixedIntegrand p o B (w t) (zc t)) = _
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => mixedIntegrand_swap o p B (zc t) (w t))
  simp only [heq, star_neg, hConj, integral_add hi hi', neg_add_rev, add_comm]

end BoundaryLayers.ConeGreen
