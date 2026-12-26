/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Energy

/-! Scalar carriers for the sharpness example. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers.Kink

variable {d : ℕ}

/-- Scalar isotropic coefficient, embedded in the existing tensor carrier. -/
def isotropic (a : Point d → ℝ) : Coeff d 1 := fun y i j =>
  if i = j then a y • 1 else 0

/-- Trigonometric profile in an arbitrary coordinate. NOTE §7. -/
def sine (r : ℝ) : ℝ := Real.sin (2 * Real.pi * r)

/-- Trigonometric profile in an arbitrary coordinate. NOTE §7. -/
def cosine (r : ℝ) : ℝ := Real.cos (2 * Real.pi * r)

/-- The scalar factor of the example. NOTE §7. -/
def scalar (r : ℝ) : ℝ := 1 + cosine r / 50

/-- Size of the projected coordinate vector e_i. NOTE §7. -/
def rho (i : Fin d) (n : Point d) : ℝ := ‖project n (basis i)‖

/-- Embed a phase-only function in the lifted scalar system. NOTE §7. -/
def profile (i : Fin d) (f : ℝ → ℝ) : Field d 1 := fun y => vec fun _ => f (y i)

/-- The exponentially decaying comparison extension. NOTE §7. -/
def extension (i : Fin d) (n : Point d) (f : ℝ → ℝ) : LiftFunction d 1 := fun z =>
  Real.exp (- (2 * Real.pi * rho i n) * z.2) • profile i f z.1

/-- Projected gradient of a scalar layer in the ambient Euclidean coordinates. -/
def grad (n : Point d) (v : LiftFunction d 1) (z : Point d × ℝ) : Point d :=
  vec fun i => liftDeriv n i v z 0

/-- Scalar bilinear energy, with the coefficient evaluated at the moving phase. -/
def pairing (a : Point d → ℝ) (n : Point d) (v w : LiftFunction d 1) : ℝ :=
  ∫ z, a (z.1 - z.2 • n) * inner ℝ (grad n v z) (grad n w z) ∂cylinderMeasure d

/-- The outward conormal of a scalar layer. NOTE §7. -/
def face (a : Point d → ℝ) (n : Point d) (v : LiftFunction d 1) (θ : Point d) : ℝ :=
  (∑ j, n j • liftFlux (isotropic a) n v j (θ, 0)) 0

/-- Explicit cell corrector and effective tensor for the laminate. NOTE §7. -/
def CellProfile (i : Fin d) (f : ℝ → ℝ) (h : ℝ) (χ : Corrector d 1)
    (H : Tensor d 1) : Prop :=
  (∀ k β, χ k β = if k = i then profile i f else 0) ∧
  ∀ k l, H k l = if k = l then (if k = i then h else 1) • 1 else 0

/-- Quantitative one-dimensional corrector information used in the layer estimates. -/
def Primitive (f : ℝ → ℝ) (h : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
  (∫ r in (0 : ℝ)..1, f r) = 0 ∧
  (49 / 50 : ℝ) ≤ h ∧ h ≤ 51 / 50 ∧
  (∀ r, deriv f r = h / scalar r - 1 ∧ |f r| ≤ 2 / 49 ∧ |deriv f r| ≤ 2 / 49) ∧
  (1 / 150 : ℝ) ≤ 2 * Real.pi * (∫ r in (0 : ℝ)..1, -f r * sine r) ∧
  2 * Real.pi * (∫ r in (0 : ℝ)..1, -f r * sine r) ≤ 1 / 98

end BoundaryLayers.Kink
