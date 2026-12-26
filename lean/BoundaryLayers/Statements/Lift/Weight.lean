/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Energy

/-! Power-weight energy on the shared cylinder. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §§7.4–7.5. The coefficient order is `2*d+6`.
The constant uses `d,m,ℓ,M,β`. -/
def LiftPowerEstimate.Stmt : Prop :=
  ∀ (d : ℕ) (β : ℝ), 2 ≤ d → -1 < β → β < 1 →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
      ∀ (G : Fin d → LiftFunction d m) (v : LiftFunction d m),
        LiftFluxData G → LiftForced bc A n 0 G v →
        MemLp (liftStack G) 2 (liftPowerMeasure d β) →
        LpBound 2 (liftPowerMeasure d β) (liftStack (fun i => liftDeriv n i v))
          (C * normLp 2 (liftPowerMeasure d β) (liftStack G))

/-- PROOF §§7.4–7.5. The coefficient order is `2*d+6`.
The constant uses `d,m,ℓ,M`. -/
def LiftEnergyBlock.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
      ∀ (i j : ℤ), i + 3 < j →
      ∀ G W : LiftLp d m, LiftEnergyEq bc A n G W →
        (∀ᵐ z ∂(cylinderMeasure d).restrict (liftSlab d j)ᶜ, G z = 0) →
        liftSlabNorm i W ≤ C * Real.sqrt ((2 : ℝ) ^ (i - j)) * ‖G‖

/-- PROOF §§7.4–7.5. The coefficient order is `2*d+6`.
The constant uses `d,m,ℓ,M,β`. -/
def LiftEnergyPower.Stmt : Prop :=
  ∀ (d : ℕ) (β : ℝ), 2 ≤ d → -1 < β → β < 1 →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
      ∀ G W : LiftLp d m, LiftEnergyEq bc A n G W →
        MemLp (⇑G) 2 (liftPowerMeasure d β) →
        LpBound 2 (liftPowerMeasure d β) (⇑W)
          (C * normLp 2 (liftPowerMeasure d β) (⇑G))

end BoundaryLayers
