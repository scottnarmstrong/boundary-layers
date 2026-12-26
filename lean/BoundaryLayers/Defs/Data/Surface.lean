/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Dio.Kappa
public import BoundaryLayers.Defs.Main.BoundaryNorms

/-! Boundary estimates before and after chart regularization. -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace BoundaryLayers

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The quantitative §7.6 estimate on all good points, including the size term. -/
def DataTwoPointBound (Ω : Domain d) (γ : ℝ) (u : Point d → Vec ι) (B : ℝ) : Prop :=
  (∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → ‖u x‖ ≤ B) ∧
  ∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x →
  ∀ y ∈ boundary Ω, 0 < boundaryKappa Ω y →
    ‖u x - u y‖ ≤
      B * dist x y * (boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω y ^ (-γ))

/-- Pointwise Hölder bound on the surface. PROOF §§6.4 and 7.6. -/
def DataHolderBound (Ω : Domain d) (α : ℝ) (u : Point d → Vec ι) (B : ℝ) : Prop :=
  ∀ x ∈ boundary Ω, ∀ y ∈ boundary Ω, ‖u x - u y‖ ≤ B * dist x y ^ α

/-- The projected classical derivative of a smooth ambient representative. PROOF §7.6. -/
def dataClassicalTangent (Ω : Domain d) (u : Point d → Vec ι) (x : Point d) :
    Vec (ι × Fin d) :=
  vec fun (a, i) => fderiv ℝ u x (project (Ω.normal x) (basis i)) a

end BoundaryLayers
