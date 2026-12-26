/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Energy

/-! Unrotated fluxes for comparison at common boundary phase. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Lifted divergence in ambient spatial slots. PROOF §7.5. -/
def dataLiftDiv (n : Point d) (F : Fin d → LiftFunction d m) (z : Point d × ℝ) : Value m :=
  ∑ i, liftDeriv n i (F i) z

/-- Outward flux on the bottom. PROOF §7.5. -/
def dataFaceFlux (n : Point d) (F : Fin d → LiftFunction d m) (θ : Point d) : Value m :=
  ∑ i, n i • F i (θ, 0)

/-- Whole flux difference on the reference profile. PROOF §7.5. -/
def dataDiffFlux (A : Coeff d m) (n₁ n₂ : Point d) (u : LiftFunction d m) :
    Fin d → LiftFunction d m :=
  fun i z => liftFlux A n₁ u i z - liftFlux A n₂ u i z

/-- Divergence-direction error on the reference flux. PROOF §7.5. -/
def dataDiffSource (A : Coeff d m) (n₁ n₂ : Point d) (u : LiftFunction d m) :
    LiftFunction d m :=
  dataLiftDiv n₁ (liftFlux A n₁ u) - dataLiftDiv n₂ (liftFlux A n₁ u)

/-- Inward primitive, read only with the integrable source provided in §7.5. -/
def dataSourcePrimitive (h : LiftFunction d m) (z : Point d × ℝ) : Value m :=
  -(∫ t in Ioi z.2, h (z.1, t))

/-- The bulk correction in the equation div(F(W) + X) = 0. PROOF §7.5. -/
def dataBulkCorrection (A : Coeff d m) (n₁ n₂ : Point d) (u : LiftFunction d m) :
    Fin d → LiftFunction d m :=
  fun i z => dataDiffFlux A n₁ n₂ u i z -
    n₂ i • dataSourcePrimitive (dataDiffSource A n₁ n₂ u) z

/-- Finite-order decay bounds used in the perturbation products. PROOF §§7.3–7.5. -/
def DataProfileJet (n : Point d) (u : LiftFunction d m) (κ η : ℝ) (j J : ℕ) (B : ℝ) :
    Prop :=
  ∀ r ≤ j, ∀ θ t, 0 ≤ t →
    (∀ i, ‖iteratedFDeriv ℝ r (liftDeriv n i u) (θ, t)‖ ≤
      B * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-(J : ℝ))) ∧
    ∀ i, ‖iteratedFDeriv ℝ r (liftDerivs [some i] u) (θ, t)‖ ≤
      B * κ ^ (-η) * (1 + κ * t) ^ (-(J : ℝ))

/-- A weighted flux and all of its first derivatives, with membership included. PROOF §7.5. -/
def DataWeightedFluxBound (s : ℝ) (F : Fin d → LiftFunction d m) (B : ℝ) : Prop :=
  LpBound 2 (liftPowerMeasure d (s - 1)) (liftStack F) B ∧
  ∀ j : Option (Fin d),
    LpBound 2 (liftPowerMeasure d (s - 1)) (liftStack (fun k => liftDerivs [j] (F k))) B

end BoundaryLayers
