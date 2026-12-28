/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Point

/-! The expansions at the rational normals for one set of data. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

/-- Expansions of every order at the points with rational normal. -/
def RegPointRational.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RationalExpansion (Fin m) D m DirichletData ∧
    RationalExpansion (NeumannIndex (D + 1) m) D m NeumannData

end BoundaryLayers
