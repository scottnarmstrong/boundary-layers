/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Principal

/-! The derivatives of the first critical order of a series of cones. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

/-- For `D ≥ 2` the derivatives of order `D + 1` of a series of cones are a function in weak `L^{D / (D - 1)}`, a series
of point masses and a series of principal values at the centers. -/
def RegSpacePrincipal.Stmt : Prop :=
  ∀ (D : ℕ) (L : ℝ), 2 ≤ D → ∃ C > 0, ∀ (ι V : Type) [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (c : ℕ → ℝ) (a : ι → Point D) (b : ι → ℕ → ℝ) (F₀ : Point D → V) (B : ι → ℝ × Point D → V)
    (F : Point D → V), ConeSeries L c a b F₀ B F →
    ∃ G w Θ, PrincipalSeries (C * ∑ i ∈ Finset.range (D + 3), c i) a G w Θ F

end BoundaryLayers
