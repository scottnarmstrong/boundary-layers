/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Kink.Scalar
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Elementary one-dimensional computations for the sharpness example. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- Used by the explicit cells and comparison modes. The coordinate marginal
of the normalized torus measure is Lebesgue measure on the unit interval. -/
def KinkCoordinateAverage.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (f : ℝ → ℝ), Continuous f →
    Integrable (fun y : Point d => f (y i)) (torus d) ∧
    average (fun y : Point d => f (y i)) = ∫ r in (0 : ℝ)..1, f r

/-- Used by the layer comparisons. The exponential profile has precisely
its stated trace and energy, through every finite order of smooth projected jets. -/
def KinkExtension.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (n : Point d), ‖n‖ = 1 → 0 < Kink.rho i n →
    ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → Function.Periodic f 1 →
    let w := Kink.extension i n f
    let p := Kink.rho i n
    LiftClass n w ∧ (∀ θ, w (θ, 0) = Kink.profile i f θ) ∧
    Kink.pairing (fun _ => 1) n w w =
      p / (4 * Real.pi) * (∫ r in (0 : ℝ)..1, (deriv f r) ^ 2) +
        Real.pi * p * (∫ r in (0 : ℝ)..1, (f r) ^ 2)

/-- Used by the layer comparisons. Each single Fourier mode solves the
lifted Laplacian and has the specified outward flux and squared energy. -/
def KinkHarmonicModes.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (n : Point d), ‖n‖ = 1 → 0 < Kink.rho i n →
    ∀ f : ℝ → ℝ, (f = Kink.sine ∨ f = Kink.cosine) →
    let w := Kink.extension i n f
    LiftClass n w ∧ LiftEquation (Kink.isotropic (fun _ => 1)) n w ∧
    (∀ θ, w (θ, 0) = Kink.profile i f θ ∧
      Kink.face (fun _ => 1) n w θ = 2 * Real.pi * Kink.rho i n * f (θ i)) ∧
    Kink.pairing (fun _ => 1) n w w = Real.pi * Kink.rho i n

/-- Used by the Dirichlet and Neumann reductions. The sine, cosine and their product have average
zero. Each squared function has average 1/2. -/
def KinkTrigAverage.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d),
    average (fun y : Point d => Kink.sine (y i)) = 0 ∧
    average (fun y : Point d => Kink.cosine (y i)) = 0 ∧
    average (fun y : Point d => Kink.sine (y i) * Kink.cosine (y i)) = 0 ∧
    average (fun y : Point d => Kink.cosine (y i) ^ 2) = 1 / 2 ∧
    average (fun y : Point d => Kink.sine (y i) ^ 2) = 1 / 2

end BoundaryLayers
