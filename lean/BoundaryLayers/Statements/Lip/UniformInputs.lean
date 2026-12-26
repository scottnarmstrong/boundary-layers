/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Coefficient rescaling for the patch estimates. -/

@[expose] public section

open Set

noncomputable section

namespace BoundaryLayers

/-- PROOF §§2.1, 2.3 and 7.4. Extend the cell jet bound by periodicity and
read it in coordinates at radius r. The factor is explicit, including at order zero. -/
def LipCoefficientRescale.Stmt : Prop :=
  ∀ {d m : ℕ} (k : ℕ) (M : ℝ) (A : Coeff d m),
    0 ≤ M → SmoothCoefficients A → CoefficientBound k M A →
    ∀ ε r : ℝ, 0 < ε → 0 < r →
      ScaledCoeffBound k r univ ((max 1 (r / ε)) ^ k * M) (oscillating A ε)

end BoundaryLayers
