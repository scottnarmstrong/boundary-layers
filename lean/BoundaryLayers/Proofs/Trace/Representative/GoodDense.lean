/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Data
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Dio.InverseMomentAndSampling.Main
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Full-measure dense good boundary locus and Lipschitz extension.
AKMP L510–527 and SZ16 L2722–2746.
 -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers

/-- The continuous extension preserves the original bound on the closure of
the good locus, so the boundary estimate holds with constant one. -/
public theorem TraceGoodRepresentative.proof : TraceGoodRepresentative.Stmt := by
  intro d Ω hd ι _
  refine ⟨1, le_rfl, ?_⟩
  intro u B hB hsize hpair
  let S : Set (Point d) := {x | x ∈ boundary Ω ∧ Diophantine (Ω.normal x)}
  have hae : ∀ᵐ x ∂surface Ω, x ∈ S := by
    have hdio := (DioBoundaryTail.proof hd Ω).2.1
    have hb : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
      ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [hdio, hb] with x hx hxb
    exact ⟨hxb, hx.2⟩
  have hclosure : boundary Ω ⊆ closure S := by
    obtain ⟨_, _, hs⟩ := DioGoodSample.proof hd Ω
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz, hzdist, _⟩ := hs S hae x hx (min ε 1) (by positivity) (min_le_right _ _)
    exact ⟨z, hz.2, hzdist.trans_le (min_le_left _ _)⟩
  have hu : LipschitzOnWith B.toNNReal u S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm, Real.coe_toNNReal B hB]
    exact hpair x hx.1 hx.2 y hy.1 hy.2
  obtain ⟨v, hv, heq⟩ := hu.extend_finite_dimension
  have hvu : ∀ᵐ x ∂surface Ω, v x = u x := by
    filter_upwards [hae] with x hx
    exact (heq hx).symm
  have hclosed : IsClosed {x | ‖v x‖ ≤ B} :=
    isClosed_le hv.continuous.norm continuous_const
  have hsub : S ⊆ {x | ‖v x‖ ≤ B} := by
    intro x hx
    change ‖v x‖ ≤ B
    rw [← heq hx]
    exact hsize x hx.1 hx.2
  have hvS : LipschitzOnWith B.toNNReal v S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [← heq hx, ← heq hy]
    exact hu.dist_le_mul x hx y hy
  have hvcl := hvS.closure hv.continuous.continuousOn
  refine ⟨v, hvu, ?_, ?_⟩
  · intro x hx
    rw [one_mul]
    exact closure_minimal hsub hclosed (hclosure hx)
  · intro x hx y hy
    simpa only [one_mul, dist_eq_norm, Real.coe_toNNReal B hB] using
      hvcl.dist_le_mul x (hclosure hx) y (hclosure hy)

end BoundaryLayers
