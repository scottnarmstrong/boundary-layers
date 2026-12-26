/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Weak smoothing on a smaller patch. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§1.2–1.3, used in §§2.1–2.2, 3.1–3.3 and 8.1. Smooth data in the
natural weak formulation give a smooth representative on a smaller closure-side patch. -/
def WeakPatchSmooth.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d)
    (bc : BoundaryCondition) (p : Point d) (r ell : ℝ) (A : Coeff d m)
    (f u : Field d m) (G W : FluxField d m),
    2 ≤ d → InDomainClass Ω D n → p ∈ closure D → 0 < r →
    Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball p r) A →
    SmoothPatch D p r f → SmoothPatch D p r G →
    PatchWeakEquation bc D p r A f G u W →
    ∃ v : Field d m, SmoothPatch D p (r / 2) v ∧
      v =ᵐ[volume.restrict (D ∩ Metric.ball p (r / 2))] u ∧
      gradVec v =ᵐ[volume.restrict (D ∩ Metric.ball p (r / 2))] W ∧
      EqOn (ellipticOp A v) (fun x => f x - fluxDiv G x) (D ∩ Metric.ball p (r / 2)) ∧
      HasBoundaryCondition bc (frontier D ∩ Metric.ball p (r / 2)) n A v
        (match bc with | .dirichlet => 0 | .conormal => normalFlux n G)

end BoundaryLayers
