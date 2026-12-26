/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Torus

/-! Volumetric oscillatory pairings with integrable weak gradients. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- The (W^{1,1}) scalar test and its weak coordinate derivatives. PROOF §8.2. -/
def CellWOneTest (Ω : Domain d) (h : Point d → ℝ) (Dh : Fin d → Point d → ℝ) : Prop :=
  Integrable h (bulk Ω) ∧ (∀ i, Integrable (Dh i) (bulk Ω)) ∧
  ∀ (φ : Point d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω.interior →
    ∀ i, (∫ x, h x * derivCoord i φ x ∂bulk Ω) = -(∫ x, Dh i x * φ x ∂bulk Ω)

end BoundaryLayers
