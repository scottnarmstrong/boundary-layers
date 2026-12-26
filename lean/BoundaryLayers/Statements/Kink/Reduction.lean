/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Kink.Scalar

/-! Reduction of the canonical adjoint data formulas for the sharpness example. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- Used in the two data reductions. The scalar effective normal block
is bounded above and below uniformly over the unit normal. -/
def KinkNormalBlock.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (f : ℝ → ℝ) (h : ℝ) (χ : Corrector d 1) (H : Tensor d 1),
    Kink.Primitive f h → Kink.CellProfile i f h χ H → ∀ n : Point d, ‖n‖ = 1 →
    let b := h * (n i) ^ 2 + Kink.rho i n ^ 2
    normalBlock H n 0 0 = b ∧ (normalBlock H n)⁻¹ 0 0 = b⁻¹ ∧
    49 / 50 ≤ b ∧ b ≤ 51 / 50

/-- Used by the Dirichlet lower and upper bounds. Only the i-th adjoint
column contributes to the sine pairing. The cell and affine terms average to zero. -/
def KinkDirichletReduction.Stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (f : ℝ → ℝ) (h : ℝ) (χ : Corrector d 1) (H : Tensor d 1),
    Kink.Primitive f h → Kink.CellProfile i f h χ H →
    let a := fun y : Point d => Kink.scalar (y i)
    let A := Kink.isotropic a
    ∀ (n : Point d) (V : CylinderCorrector d 1), DirichletLayers A χ n V →
      DirichletLift A n (fun θ => -Kink.profile i f θ) (V i 0) ∧
      Integrable (fun θ => Kink.sine (θ i) * Kink.face a n (V i 0) θ) (torus d) ∧
      average (dirichletIntegrand A H χ V n (Kink.profile i Kink.sine)) 0 =
        n i / (h * (n i) ^ 2 + Kink.rho i n ^ 2) *
          average (fun θ => Kink.sine (θ i) * Kink.face a n (V i 0) θ)

/-- Used by the Neumann lower and upper bounds. The effective (i,j,0)
entry selects the j-th adjoint cell column and the correct primal prefactor. -/
def KinkNeumannReduction.Stmt : Prop :=
  ∀ {d : ℕ} (i j : Fin d), j ≠ i →
    ∀ (f : ℝ → ℝ) (h : ℝ) (χ : Corrector d 1) (H : Tensor d 1),
    Kink.Primitive f h → Kink.CellProfile i f h χ H →
    let A := Kink.isotropic (fun y : Point d => Kink.scalar (y i))
    ∀ (n : Point d) (V : CylinderCorrector d 1), NeumannLayers A H χ n V →
    ∀ g : Point d → Vec (NeumannIndex d 1),
    (∀ θ a, g θ a = if a.1 = i ∧ a.2.1 = j then Kink.sine (θ i) else 0) →
    NeumannLift A n (Kink.profile i (fun r => -n j / 50 * Kink.cosine r)) (V j 0) ∧
    Integrable (fun θ => Kink.cosine (θ i) * V j 0 (θ, 0) 0) (torus d) ∧
    (neumannPrefactor H n i).mulVec
      (fun β => average (neumannMeanIntegrand χ V n g j) β) 0 =
      h * n i / (h * (n i) ^ 2 + Kink.rho i n ^ 2) *
        (2 * Real.pi * n j * average (fun θ => Kink.cosine (θ i) * V j 0 (θ, 0) 0))

end BoundaryLayers
