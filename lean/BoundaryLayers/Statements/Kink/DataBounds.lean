/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Kink.Scalar

/-! Bounds at good normals for the sharpness example. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- Used by the sphere non-differentiability argument for Dirichlet data.
The constants are absolute and valid for every good normal with n_i >= 3/4. -/
def KinkDirichletDataBounds.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (f : ℝ → ℝ) (h : ℝ) (χ : Corrector d 1) (H : Tensor d 1),
    Kink.Primitive f h → Kink.CellProfile i f h χ H →
    let A := Kink.isotropic (fun y : Point d => Kink.scalar (y i))
    ∀ (Ω : Domain d) (g : BoundaryInput d (Fin 1)) (u : Field d 1),
    (∀ z, g z = Kink.profile i Kink.sine z.2) → DirichletData Ω A H χ g u →
    ∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
    let n := Ω.normal x
    3 / 4 ≤ n i → Kink.rho i n / 1000 ≤ u x 0 ∧ u x 0 ≤ Kink.rho i n / 25

/-- Used by the sphere non-differentiability argument for Neumann data.
The negative of the canonical (i,j,0) entry is comparable to rho on the cone.
The sign and upper bound hold at all good normals with n_i >= 3/4. -/
def KinkNeumannDataBounds.Stmt : Prop :=
  ∀ {d : ℕ} (i j : Fin d), j ≠ i →
    ∀ (f : ℝ → ℝ) (h : ℝ) (χ : Corrector d 1) (H : Tensor d 1),
    Kink.Primitive f h → Kink.CellProfile i f h χ H →
    let A := Kink.isotropic (fun y : Point d => Kink.scalar (y i))
    ∀ (Ω : Domain d) (g : BoundaryInput d (NeumannIndex d 1))
      (u : Point d → Vec (NeumannIndex d 1)),
    (∀ z a, g z a = if a.1 = i ∧ a.2.1 = j then Kink.sine (z.2 i) else 0) →
    NeumannData Ω A H χ g u →
    ∀ x ∈ boundary Ω, Diophantine (Ω.normal x) →
    let n := Ω.normal x
    3 / 4 ≤ n i → 0 ≤ -u x (i, j, 0) ∧ -u x (i, j, 0) ≤ Kink.rho i n / 25 ∧
      (Kink.rho i n / 2 ≤ |n j| → Kink.rho i n / 1000 ≤ -u x (i, j, 0))

end BoundaryLayers
