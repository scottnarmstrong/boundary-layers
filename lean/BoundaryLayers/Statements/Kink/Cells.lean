/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Kink.Scalar

/-! Laminate coefficients and exact cell solutions for the sharpness example. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- Used by the cell and layer estimates. The scalar coefficient has
exact pointwise bounds, and the tensor is self-adjoint, smooth and elliptic. -/
def KinkCoefficient.Stmt : Prop :=
  (∀ r : ℝ, (49 / 50 : ℝ) ≤ Kink.scalar r ∧ Kink.scalar r ≤ 51 / 50) ∧
  ContDiff ℝ ∞ Kink.scalar ∧ Function.Periodic Kink.scalar 1 ∧
  ∀ {d : ℕ} (i : Fin d),
    let A := Kink.isotropic (fun y : Point d => Kink.scalar (y i))
    Elliptic (49 / 50) A ∧ SmoothCoefficients A ∧ adjoint A = A

/-- Used by the cell construction and the Dirichlet comparison.
Existence of the normalized periodic primitive and exact rational bounds. -/
def KinkPrimitive.Stmt : Prop :=
  ∃ (f : ℝ → ℝ) (h : ℝ), Kink.Primitive f h

/-- Used by the main example and both data reductions. The explicitly
specified corrector and diagonal effective tensor satisfy the existing cell interface. -/
def KinkCells.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (f : ℝ → ℝ) (h : ℝ), Kink.Primitive f h →
    let A := Kink.isotropic (fun y : Point d => Kink.scalar (y i))
    ∃ χ H, HasCells A χ χ H ∧ Kink.CellProfile i f h χ H

/-- Used to invoke DataExists. The given sole-entry inputs are smooth
and periodic, including when the dimension is two. -/
def KinkInputSmooth.Stmt : Prop :=
  ∀ {d : ℕ} (i j : Fin d) (gD : BoundaryInput d (Fin 1))
    (gN : BoundaryInput d (NeumannIndex d 1)),
    (∀ z, gD z = Kink.profile i Kink.sine z.2) →
    (∀ z a, gN z a = if a.1 = i ∧ a.2.1 = j then Kink.sine (z.2 i) else 0) →
    SmoothDatum gD ∧ SmoothDatum gN

end BoundaryLayers
