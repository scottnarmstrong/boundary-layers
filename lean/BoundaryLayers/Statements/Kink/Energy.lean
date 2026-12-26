/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Kink.Scalar

/-! Finite-energy testing for the sharpness example. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- Used in KinkGreen. Compact-depth smooth tests in the cylinder
retain the true outward flux at depth zero. -/
def KinkCompactGreen.Stmt : Prop :=
  ∀ {d : ℕ} (a : Point d → ℝ), ContDiff ℝ ∞ a → Periodic a →
    ∀ (n : Point d) (v w : LiftFunction d 1), LiftClass n v →
    LiftTest .conormal w → LiftEquation (Kink.isotropic a) n v →
    Integrable (fun θ => Kink.face a n v θ * w (θ, 0) 0) (torus d) ∧
    Integrable (fun z => a (z.1 - z.2 • n) *
      inner ℝ (Kink.grad n v z) (Kink.grad n w z)) (cylinderMeasure d) ∧
    Kink.pairing a n v w = average (fun θ => Kink.face a n v θ * w (θ, 0) 0)

/-- Used in KinkGreen. Cutting off the depth approximates the projected
energy of a lift while retaining its full bottom trace. -/
def KinkTraceApprox.Stmt : Prop :=
  ∀ {d : ℕ} (n : Point d), ‖n‖ = 1 → ∀ v : LiftFunction d 1, LiftClass n v →
    ∀ ε : ℝ, 0 < ε → ∃ w : LiftFunction d 1, LiftTest .conormal w ∧
      (∀ θ, w (θ, 0) = v (θ, 0)) ∧
      LpBound 2 (cylinderMeasure d) (fun z => Kink.grad n w z - Kink.grad n v z) ε

/-- Used by both layer bounds. Smooth bounded scalar coefficients and finite
projected energy suffice for Green's identity on the half-cylinder. -/
def KinkGreen.Stmt : Prop :=
  ∀ {d : ℕ} (a : Point d → ℝ) (M : ℝ), ContDiff ℝ ∞ a → Periodic a →
    (∀ y, |a y| ≤ M) → ∀ (n : Point d), ‖n‖ = 1 →
    ∀ (v w : LiftFunction d 1), LiftClass n v → LiftClass n w →
    LiftEquation (Kink.isotropic a) n v →
    Integrable (fun θ => Kink.face a n v θ * w (θ, 0) 0) (torus d) ∧
    Kink.pairing a n v w = average (fun θ => Kink.face a n v θ * w (θ, 0) 0)

/-- Used by both layer bounds. Squared Cauchy--Schwarz with scalar weight,
and energy comparison with the unit weight. All integrals involved are integrable. -/
def KinkEnergyAlgebra.Stmt : Prop :=
  ∀ {d : ℕ} (a : Point d → ℝ) (l M : ℝ), Continuous a → 0 ≤ l →
    (∀ y, l ≤ a y ∧ a y ≤ M) → ∀ (n : Point d) (v w : LiftFunction d 1),
    LiftClass n v → LiftClass n w →
    Integrable (fun z => a (z.1 - z.2 • n) *
      inner ℝ (Kink.grad n v z) (Kink.grad n w z)) (cylinderMeasure d) ∧
    0 ≤ Kink.pairing a n v v ∧
    l * Kink.pairing (fun _ => 1) n v v ≤ Kink.pairing a n v v ∧
    Kink.pairing a n v w ^ 2 ≤ Kink.pairing a n v v * Kink.pairing a n w w ∧
    Kink.pairing a n v v ≤ M * Kink.pairing (fun _ => 1) n v v

/-- Used in the Dirichlet comparison. The signed coefficient error is
controlled by the unweighted energy of the two layers. -/
def KinkEnergyPerturbation.Stmt : Prop :=
  ∀ {d : ℕ} (a : Point d → ℝ) (η : ℝ), Continuous a → (∀ y, |a y - 1| ≤ η) →
    ∀ (n : Point d) (v w : LiftFunction d 1), LiftClass n v → LiftClass n w →
    (Kink.pairing a n v w - Kink.pairing (fun _ => 1) n w v) ^ 2 ≤
      η ^ 2 * Kink.pairing (fun _ => 1) n v v * Kink.pairing (fun _ => 1) n w w

end BoundaryLayers
