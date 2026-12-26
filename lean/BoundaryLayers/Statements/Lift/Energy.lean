/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Energy

/-! Variational construction and regularity of projected gradients. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

/-- PROOF §§7.1 and 7.4. Lax–Milgram for the projected-energy completion.
The norm bound uses only the lower coercivity constant. -/
def LiftEnergySolve.Stmt : Prop :=
  ∀ (d m : ℕ) (bc : BoundaryCondition) (A : Coeff d m) (ℓ : ℝ),
    SmoothCoefficients A → Elliptic ℓ A →
    ∀ n : Point d, ∀ G : LiftLp d m,
    ∃ W : LiftLp d m, LiftEnergyEq bc A n G W ∧ ‖W‖ ≤ ℓ⁻¹ * ‖G‖ ∧
      ∀ W', LiftEnergyEq bc A n G W' → W' = W

/-- PROOF §7.1. Phase differentiation supplies all weak phase jets.
The bound through order `r` uses only `d,m,ℓ,M,r` and coefficient order `r`. -/
def LiftEnergyPhase.Stmt : Prop :=
  ∀ (d r : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound r M A →
    ∀ (bc : BoundaryCondition) (n : Point d) (G : Fin d → LiftFunction d m),
      LiftFluxData G →
    ∀ (hG : MemLp (liftStack G) 2 (cylinderMeasure d)) (W : LiftLp d m),
      LiftEnergyEq bc A n (hG.toLp (liftStack G)) W →
    ∃ J : List (Fin d) → LiftLp d m, J [] = W ∧
      (∀ w i, LiftWeakStep (some i) (J w) (J (i :: w))) ∧
      ∀ w, w.length ≤ r → ‖J w‖ ≤ C * liftFluxJet G r

/-- PROOF §7.1. The projected curl and interior equation recover all depth jets.
Their bound through order `r` uses `d,m,ℓ,M,B,r` and coefficient order `r`. -/

def LiftEnergyNormal.Stmt : Prop :=
  ∀ (d r : ℕ), 2 ≤ d → ∀ (m : ℕ) (ℓ M B : ℝ), 0 < ℓ → 0 ≤ M → 0 ≤ B →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound r M A →
    ∀ (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
    ∀ (G : Fin d → LiftFunction d m), LiftFluxData G →
    ∀ (hG : MemLp (liftStack G) 2 (cylinderMeasure d)) (W : LiftLp d m),
      LiftEnergyEq bc A n (hG.toLp (liftStack G)) W →
    ∀ J : List (Fin d) → LiftLp d m, J [] = W →
      (∀ w i, LiftWeakStep (some i) (J w) (J (i :: w))) →
      (∀ w, w.length ≤ r → ‖J w‖ ≤ B * liftFluxJet G r) →
    ∃ K : List (Option (Fin d)) → LiftLp d m, K [] = W ∧
      (∀ w i, LiftWeakStep i (K w) (K (i :: w))) ∧
      ∀ w, w.length ≤ r → ‖K w‖ ≤ C * liftFluxJet G r

/-- PROOF §7.1. Smooth recovery of a periodic flux from all-order coordinate jets.
Every derivative has the supplied almost-everywhere gradient-jet value. -/
def LiftEnergySmooth.Stmt : Prop :=
  ∀ (d m : ℕ) (K : List (Option (Fin d)) → LiftLp d m),
    (∀ w i, LiftWeakStep i (K w) (K (i :: w))) →
      ∃ F : Fin d → LiftFunction d m, LiftFluxData F ∧
        ∀ w, liftDerivs w (liftStack F) =ᵐ[cylinderMeasure d] ⇑(K w)

/-- PROOF §7.1. Extend a smooth field on the closed cylinder across the flat face.
The conclusion includes equality on the face. -/
def LiftSmoothExtension.Stmt : Prop :=
  ∀ (d m : ℕ) (v : LiftFunction d m), ContDiffOn ℝ ∞ v (cylinder d) →
    ∃ u : LiftFunction d m, SmoothNear (cylinder d) u ∧ EqOn u v (cylinder d)

end BoundaryLayers
