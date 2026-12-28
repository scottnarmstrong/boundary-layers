/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Structure

/-! The structure of the homogenized boundary data, and their optimal regularity. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

/-- The kernel of the homogenized Dirichlet data is a smooth function plus a rapidly convergent series of cones at the
rational directions. -/
def Structure.Dirichlet.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → StructureEstimate (Fin m) D m DirichletData

/-- The kernel of the homogenized Neumann data has the same structure. -/
def Structure.Neumann.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → StructureEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- The homogenized Dirichlet data belong to `B^{1 + D / p}_{p,∞}`, `D = d - 1`, and to
`W^{s,p}` for `s < 1 + D / p`. -/
def Regularity.Dirichlet.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RegularityEstimate (Fin m) D m DirichletData

/-- The homogenized Neumann data belong to the same spaces. -/
def Regularity.Neumann.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RegularityEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- In dimension two the derivative of the homogenized data is a Lipschitz function plus a series of jumps. -/
def Regularity.Jumps.Stmt : Prop :=
  ∀ m : ℕ, 0 < m → JumpEstimate (Fin m) m DirichletData ∧ JumpEstimate (NeumannIndex 2 m) m NeumannData

/-- The homogenized data are differentiable at every point with irrational normal. -/
def Regularity.Differentiable.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → DifferentiabilityEstimate (Fin m) D m DirichletData ∧
    DifferentiabilityEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- One kink excludes all other spaces on the critical line. -/
def Regularity.Sharp.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → SharpnessEstimate (Fin m) D m DirichletData ∧
    SharpnessEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- Without kinks the homogenized data have one more derivative. -/
def Regularity.NoKink.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → NoKinkEstimate (Fin m) D m DirichletData ∧
    NoKinkEstimate (NeumannIndex (D + 1) m) D m NeumannData

end BoundaryLayers
