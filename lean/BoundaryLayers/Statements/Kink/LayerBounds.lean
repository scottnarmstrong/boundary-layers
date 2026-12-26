/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Kink.Scalar

/-! Quantitative comparisons for the sharpness example. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- Used by both data bounds. At a good normal the projected coordinate
has strictly positive length, and its square is one minus the squared normal coordinate. -/
def KinkRho.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (n : Point d), ‖n‖ = 1 →
    Kink.rho i n ^ 2 = 1 - n i ^ 2 ∧
    (∀ j : Fin d, j ≠ i → (n j) ^ 2 ≤ Kink.rho i n ^ 2) ∧
    (Diophantine n → 0 < Kink.rho i n)

/-- Used in the Dirichlet data estimate. The coefficient error is at most rho/250, so the sine
pairing of the outward flux is positive and comparable to rho uniformly over the normal. -/
def KinkDirichletLayer.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (f : ℝ → ℝ) (h : ℝ), Kink.Primitive f h →
    ∀ n : Point d, ‖n‖ = 1 → 0 < Kink.rho i n →
    let a := fun y : Point d => Kink.scalar (y i)
    ∀ v : LiftFunction d 1, DirichletLift (Kink.isotropic a) n
      (fun θ => -Kink.profile i f θ) v →
    let b := average (fun θ => Kink.sine (θ i) * Kink.face a n v θ)
    Integrable (fun θ => Kink.sine (θ i) * Kink.face a n v θ) (torus d) ∧
    Kink.rho i n / 400 ≤ b ∧ b ≤ Kink.rho i n / 50

/-- Used in the Neumann data estimate. An outward cosine flux with
amplitude -n_j/50 gives the two exact comparison bounds, including n_j = 0. -/
def KinkNeumannLayer.Stmt : Prop :=
  ∀ {d : ℕ} (i j : Fin d) (n : Point d), ‖n‖ = 1 → 0 < Kink.rho i n →
    let a := fun y : Point d => Kink.scalar (y i)
    ∀ v : LiftFunction d 1, NeumannLift (Kink.isotropic a) n
      (Kink.profile i (fun r => -n j / 50 * Kink.cosine r)) v →
    let b := 2 * Real.pi * n j * average (fun θ => Kink.cosine (θ i) * v (θ, 0) 0)
    Integrable (fun θ => Kink.cosine (θ i) * v (θ, 0) 0) (torus d) ∧
    -(n j) ^ 2 / (98 * Kink.rho i n) ≤ b ∧
      b ≤ -(n j) ^ 2 / (102 * Kink.rho i n)

end BoundaryLayers
