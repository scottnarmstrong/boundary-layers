/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Rate.Boundary

/-! Local regularity of the homogenized test weights. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff BigOperators Topology

noncomputable section

namespace BoundaryLayers

open Classical in
/-- PROOF §6.4, used in all five patch errors. Constants depend on the domain,
dimensions, the constant coefficient tensor and its ellipticity, the cover
overlap bound and the derivative order. The threshold is for the patch sizes. -/
def RatePatchTests.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (H : Tensor d m) (ell : ℝ) (N B : ℕ),
    2 ≤ d → Elliptic ell (fun _ => H) →
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < C ∧
      ∀ (good : Set (Point d)) (h A : ℝ) (P : DioCoverData Ω good h A),
        0 < h → (∀ x ∈ P.centers, P.scale x ≤ ρ) →
        (∀ z, (P.centers.filter fun x => z ∈ Metric.ball x (P.scale x / 5)).card ≤ B) →
        ∀ (bc : BoundaryCondition) (F φ : Field d m),
          ContDiff ℝ ∞ F → HasCompactSupport F →
          tsupport F ⊆ rateTestRegion Ω P.centers P.scale P.tangentPoint →
          BdryTestSolution Ω bc (adjoint (fun _ => H)) (rateAdjointSource Ω bc F) φ →
          ∃ M : Point d → ℝ,
            MemLp F 2 (bulk Ω) ∧
            (∀ x ∈ P.centers, 0 ≤ M x ∧
              let Q := boundary Ω ∩ Metric.ball x (P.scale x / 20)
              SmoothNear Q (rateTestWeight (m := m) Ω bc φ) ∧
              ScaledDerivBound N (P.scale x) Q (M x) (rateTestWeight Ω bc φ)) ∧
            (∑ x ∈ P.centers, P.scale x ^ (d - 1) * M x ^ 2) ≤
              C * normLp 2 (bulk Ω) F ^ 2

end BoundaryLayers
