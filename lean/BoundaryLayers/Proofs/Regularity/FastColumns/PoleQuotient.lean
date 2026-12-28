/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.PoleLift

/-! Coordinates on the quotient by a lifted fast graph. -/

noncomputable section

open ContinuousLinearMap

namespace BoundaryLayers.FastColumns

variable {F U W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

public theorem slow_flux_projection {fast : F →L[ℂ] U} {o : LayerOps U W G}
    (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (ht : ∀ u, adjoint fast u = 0 → o.tangent u = 0)
    (hp : ∀ u, adjoint fast u = 0 → adjoint fast (o.phase u) = 0)
    (hpf : ∀ f, fast (adjoint fast (o.phase (fast f))) = o.phase (fast f))
    (z : U × U) :
    slowProjection fast hf (o.generator z).2 = slowPhase fast o.phase hp (slowProjection fast hf z.2) := by
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro v
  let q := fun u : U => u - fast (adjoint fast u)
  have hq (u : U) : adjoint fast (q u) = 0 := by
    simp only [q, map_sub, fast_adjoint_apply hf, sub_self]
  have test (u : U) : inner ℂ (q v) u = inner ℂ v (q u) := by
    simp only [q, inner_sub_left, inner_sub_right, ← adjoint_inner_right (A := fast),
      ← adjoint_inner_left (A := fast)]
  have hhide (u : U) : inner ℂ (q v) (o.phase (fast (adjoint fast u))) = 0 := by
    rw [← hpf (adjoint fast u), ← adjoint_inner_left, hq, inner_zero_left]
  change inner ℂ v (q (o.generator z).2) = inner ℂ v (o.phase (q z.2))
  rw [← test, slow_flux_generator (ht _ (hq _))]
  have hs : o.phase z.2 = o.phase (q z.2) + o.phase (fast (adjoint fast z.2)) := by
    rw [← map_add]
    congr 1
    dsimp [q]
    abel
  rw [hs, inner_add_right, hhide, add_zero, test]
  have hmem := hp (q z.2) (hq z.2)
  change inner ℂ v (o.phase (q z.2) - fast (adjoint fast (o.phase (q z.2)))) = _
  rw [hmem, map_zero, sub_zero]

/-- The fast flux minus the flux on the forward graph annihilates the
lifted forward graph. Its quotient diagonal acts in backward coordinates. -/
public theorem backward_residual_intertwines {fast : F →L[ℂ] U} {o : LayerOps U W G}
    {X Y : F →L[ℂ] F} (hX : GraphInvariant (compress fast o).generator X)
    (hY : GraphInvariant (compress fast o).generator Y) (b : F) :
    let r := fun z : U × U => adjoint fast z.2 - X (adjoint fast z.1)
    r (o.generator (0, fast (Y b - X b))) =
      (Y - X) (graphGenerator (compress fast o).generator Y b) := by
  let N := (compress fast o).generator
  let J := ((adjoint fast).comp (snd ℂ U U)) - X.comp ((adjoint fast).comp (fst ℂ U U))
  change J (o.generator (0, fast (Y b - X b))) = _
  have hstate : (0, fast (Y b - X b)) = (fast b, fast (Y b)) - (fast b, fast (X b)) := by
    rw [Prod.mk_sub_mk, sub_self, map_sub]
  rw [hstate, map_sub, map_sub]
  have ident (A : F →L[ℂ] F) :
      J (o.generator (fast b, fast (A b))) = (N (b, A b)).2 - X (N (b, A b)).1 := by
    change adjoint fast (o.generator (fast b, fast (A b))).2 -
      X (adjoint fast (o.generator (fast b, fast (A b))).1) = _
    rw [compress_generator]
  rw [ident Y, ident X, hY, hX, sub_self, sub_zero]
  rfl

end BoundaryLayers.FastColumns
