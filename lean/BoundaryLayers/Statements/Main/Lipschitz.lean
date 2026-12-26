/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Lipschitz

/-! The homogenized data are Lipschitz, and an example which is not differentiable. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

/-- Dirichlet: the homogenized datum has a Lipschitz representative. The order `k` depends on
`d` only. -/
def Lipschitz.Dirichlet.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ m : ℕ, 0 < m →
    LipschitzEstimate (Fin m) d m DirichletData k

/-- Neumann: the homogenized first-order datum, the array inside the tangential derivative, has a
Lipschitz representative. -/
def Lipschitz.Neumann.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ m : ℕ, 0 < m →
    LipschitzEstimate (NeumannIndex d m) d m NeumannData k

/-- Sharpness: on the unit ball, for a scalar equation with a trigonometric coefficient
and trigonometric data, neither homogenized datum has a representative that is differentiable
along the boundary at `e₁`. -/
def Lipschitz.Sharp.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
  ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
    (∃ ell, Elliptic ell (kinkCoefficient d hd)) ∧ SmoothCoefficients (kinkCoefficient d hd) ∧
    SmoothDatum (kinkDirichlet d hd) ∧ SmoothDatum (kinkNeumann d hd) ∧
    ∃ χ χstar H gD gN, HasCells (kinkCoefficient d hd) χ χstar H ∧
      DirichletData Ω (kinkCoefficient d hd) H χstar (kinkDirichlet d hd) gD ∧
      NeumannData Ω (kinkCoefficient d hd) H χstar (kinkNeumann d hd) gN ∧
      NoDerivativeAt Ω gD (basis ⟨0, by omega⟩) ∧ NoDerivativeAt Ω gN (basis ⟨0, by omega⟩)

end BoundaryLayers
