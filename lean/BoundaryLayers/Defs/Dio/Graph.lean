/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Geometry

/-! Pointwise formulas on a tangent plane and its boundary graph. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers
variable {d : ℕ}

/-- Coordinate parametrization of the graph from `BoundaryGraph`. AKMP L1434–1450. -/
def dioGraphPoint (p n : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (z : Point (d - 1)) : Point d :=
  p + E z - h z • n

/-- Surface Jacobian in orthonormal tangent coordinates. AKMP L1445–1450. -/
def dioGraphJacobian (h : Point (d - 1) → ℝ) (z : Point (d - 1)) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2)

end BoundaryLayers
