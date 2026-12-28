/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import BoundaryLayers.Proofs.Regularity.BallSlope.Decay

/-! Integrability of the finite Green form with one decaying layer. -/

open Set MeasureTheory

namespace BoundaryLayers.ConeGreen

variable {U W G : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

public theorem mixed_integrable_of_bound (o p : LayerOps U W G) (B : W →L[ℂ] G)
    {z w : ℝ → U × U} (hz : Continuous z) (hw : Continuous w)
    {D C b : ℝ} (hb : 0 < b) (_hD : 0 ≤ D)
    (hdec : ∀ t ≥ 0, ‖z t‖ ≤ C * Real.exp (-(t * b)))
    (hbound : ∀ t ≥ 0, ‖w t‖ ≤ D) :
    IntegrableOn (fun t => mixedIntegrand o p B (z t) (w t)) (Ioi 0) := by
  let M := ‖B‖ * ‖fixedDepthMap p‖ * ‖o.flux‖ + ‖B‖ * ‖p.flux‖ * ‖fixedDepthMap o‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by have h := (norm_nonneg _).trans (hdec 0 le_rfl); simpa using h
  have hc : Continuous (fun t => mixedIntegrand o p B (z t) (w t)) := by
    change Continuous (fun t => inner ℂ (B (fixedDepthMap p (w t))) (o.flux (z t)) +
      inner ℂ (p.flux (w t)) (B (fixedDepthMap o (z t))))
    exact ((B.continuous.comp ((fixedDepthMap p).continuous.comp hw)).inner
      (o.flux.continuous.comp hz)).add ((p.flux.continuous.comp hw).inner
      (B.continuous.comp ((fixedDepthMap o).continuous.comp hz)))
  refine BallSlope.decay_integrable (C := M * C * D) hb hc fun t ht => ?_
  refine (mixedIntegrand_norm_le o p B (z t) (w t)).trans ?_
  calc
    _ ≤ M * ((C * Real.exp (-(t * b))) * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hdec t ht) (hbound t ht)
        (norm_nonneg _) (by positivity)) hM
    _ = _ := by ring

end BoundaryLayers.ConeGreen
