/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Kink.Scalar

/-! Geometry and the representative argument for the sharpness example. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- Used by the example on an arbitrary Domain representative of the
unit ball. Its prescribed outward normal must be the radial unit normal. -/
def KinkBallNormal.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → Ω.interior = Metric.ball 0 1 →
    boundary Ω = Metric.sphere 0 1 ∧ ∀ x ∈ boundary Ω, Ω.normal x = x

/-- Used to rule out differentiability of either scalar output component.
The lower estimate is needed only in the two opposite tangent cones about ±e_j.
Surface almost-everywhere bounds suffice for every representative. -/
def KinkSphereNoDerivative.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → Ω.interior = Metric.ball 0 1 →
    ∀ (i j : Fin d), j ≠ i → ∀ (u : Point d → ℝ),
    (∀ᵐ x ∂surface Ω, x ∈ boundary Ω ∧ ((3 / 4 : ℝ) ≤ x i →
      0 ≤ u x ∧ u x ≤ Kink.rho i x / 25 ∧
      (Kink.rho i x / 2 ≤ |x j| → Kink.rho i x / 1000 ≤ u x))) →
    ∀ v : Point d → ℝ, v =ᵐ[surface Ω] u →
      ¬ DifferentiableWithinAt ℝ v (boundary Ω) (basis i)

end BoundaryLayers
