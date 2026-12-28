/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Structure
public import BoundaryLayers.Defs.Regularity.Principal

/-! The derivatives of order `d` of the homogenized data. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

/-- In dimension `d = D + 1 ≥ 3` the derivatives of order `d` of the homogenized data in local coordinates are the sum
of a function in weak `L^{D / (D - 1)}`, of a series of point masses and of a series of principal values, both at points
with rational normal. -/
def Regularity.Principal.Stmt : Prop :=
  ∀ D m : ℕ, 2 ≤ D → 0 < m →
    (LocalEstimate (Fin m) D m DirichletData (D + 2) fun Ω U ψ N F =>
      ∃ (I : Type) (_ : Countable I) (a : I → Point D) (G : _) (w : _) (Θ : _),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) ∧ PrincipalSeries N a G w Θ F) ∧
    LocalEstimate (NeumannIndex (D + 1) m) D m NeumannData (D + 2) fun Ω U ψ N F =>
      ∃ (I : Type) (_ : Countable I) (a : I → Point D) (G : _) (w : _) (Θ : _),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) ∧ PrincipalSeries N a G w Θ F

end BoundaryLayers
