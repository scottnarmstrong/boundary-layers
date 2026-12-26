/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Poincaré, zero trace, and Hardy on convex caps and the reference domain. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.1, used in §§1.2, 2.1–2.3, 3.1–3.3 and 5.2. The cap mean estimate in
a form for every bounded convex open set of diameter at most `L`. The constant uses d. -/
def ConvexMeanPoincare.Stmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∃ C > 0, ∀ {m : ℕ} (U : Set (Point d)) (L : ℝ),
    IsOpen U → U.Nonempty → Convex ℝ U → 0 < L →
    (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ L) →
    ∀ v : Field d m, SmoothNear (closure U) v →
      Integrable v (volume.restrict U) ∧ MemLp (gradVec v) 2 (volume.restrict U) ∧
      LpBound 2 (volume.restrict U) (fun x => v x - volumeMean U v)
        (C * L * normLp 2 (volume.restrict U) (gradVec v))

/-- PROOF §1.1, used in §§1.2, 2.1–2.3, 3.1 and 5.1. Dirichlet cap Poincaré with
values prescribed only on the true face. The constant uses d and holds at all radii. -/
def CapZeroPoincare.Stmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∃ C > 0,
    ∀ {m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
      InDomainClass Ω D n → ∀ p ∈ frontier D, ∀ r : ℝ, 0 < r →
      ∀ v : Field d m, SmoothNear (closure (D ∩ Metric.ball p r)) v →
        EqOn v 0 (frontier D ∩ Metric.ball p r) →
        MemLp (gradVec v) 2 (volume.restrict (D ∩ Metric.ball p r)) ∧
        LpBound 2 (volume.restrict (D ∩ Metric.ball p r)) v
          (C * r * normLp 2 (volume.restrict (D ∩ Metric.ball p r)) (gradVec v))

/-- PROOF §1.1, used in §5.1. The reference-domain Hardy constant can use Ω and d. -/
def DomainHardy.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0, ∀ {m : ℕ} (v : Field d m),
    SmoothNear (closure Ω.interior) v → EqOn v 0 (boundary Ω) →
    MemLp (gradVec v) 2 (bulk Ω) ∧
    LpBound 2 (bulk Ω) (fun x => (Metric.infDist x (boundary Ω))⁻¹ • v x)
      (C * normLp 2 (bulk Ω) (gradVec v))

end BoundaryLayers
