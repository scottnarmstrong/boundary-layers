/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase

/-! The homogenized data near single points of the boundary, and an example with a kink at every rational normal. -/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers

/-- The expansions at the points with rational normal, with constants linear in the datum, and the characterization of
the kinks by the first coefficient. -/
def PointExpansion.Rational.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → RationalEstimate (Fin m) D m DirichletData ∧
    RationalEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- Taylor expansions of every order at the points with Diophantine normal, with uniform bounds: on each of the sets
`diophantineSet Ω κ σ` the homogenized data agree to every order with one smooth function. -/
def PointExpansion.Diophantine.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → DiophantineEstimate (Fin m) D m DirichletData ∧
    DiophantineEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- For `σ > d / D`, where `d = D + 1`, the complement of `diophantineSet Ω κ σ` in the boundary has measure at most
`C κ ^ D`. In particular almost every boundary point belongs to one of these sets. -/
def PointExpansion.Measure.Stmt : Prop :=
  ∀ (D : ℕ) (Ω : Domain (D + 1)) (σ : ℝ), 1 ≤ D → ((D : ℝ) + 1) / D < σ →
    (∃ C : ℝ, ∀ κ, 0 < κ → κ ≤ 1 →
      surface Ω (boundary Ω \ diophantineSet Ω κ σ) ≤ ENNReal.ofReal (C * κ ^ D)) ∧
    ∀ᵐ x ∂surface Ω, ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ x ∈ diophantineSet Ω κ σ

/-- The kernels of the homogenized data have expansions at the rational directions with all derivatives in the
phase. -/
def PointExpansion.Kernels.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → 0 < m → KernelPhaseEstimate (Fin m) D m DirichletData ∧
    KernelPhaseEstimate (NeumannIndex (D + 1) m) D m NeumannData

/-- For fixed inputs the outputs of the two layer problems have such expansions, and so have the pairings. -/
def PointExpansion.Layers.Stmt : Prop :=
  ∀ D m : ℕ, 1 ≤ D → LayerPhaseEstimate D m

/-- Kinks at every rational normal. Let `a` be a smooth periodic function all of whose Fourier coefficients of nonzero
frequency are different from zero, and let `u` be orthogonal to no nonzero lattice vector. For all but countably many
`η` with `|η| sup |a| < 1 / 2`, the homogenized data for the coefficient `(1 + η a) I` on the unit ball have a kink at
every rational normal, and the homogenized Neumann datum is discontinuous there, for every choice of its values on a set
of measure zero. -/
def KinksEverywhere.Stmt : Prop :=
  ∀ (D : ℕ) (a : Point (D + 1) → ℝ) (u : Point (D + 1)) (S : ℝ), 1 ≤ D → TorusSmooth a → (∀ y, |a y| ≤ S) →
    (∀ j : Fin (D + 1) → ℤ, j ≠ 0 → cellCoeff (fun y => (a y : ℂ)) j ≠ 0) →
    (∀ j : Fin (D + 1) → ℤ, j ≠ 0 → inner ℝ u (lattice j) ≠ 0) →
    (∃ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1) ∧ SmoothDatum (denseDirichlet a u) ∧
    SmoothDatum (denseNeumann a u) ∧ ∃ Z : Set ℝ, Z.Countable ∧ ∀ η ∉ Z, |η| * S < 1 / 2 →
      (∃ ell, Elliptic ell (denseCoefficient a η)) ∧ SmoothCoefficients (denseCoefficient a η) ∧
      ∃ χ χstar H, HasCells (denseCoefficient a η) χ χstar H ∧
        ∀ Ω : Domain (D + 1), Ω.interior = Metric.ball 0 1 → ∃ gD gN h,
          DirichletData Ω (denseCoefficient a η) H χstar (denseDirichlet a u) gD ∧
          NeumannData Ω (denseCoefficient a η) H χstar (denseNeumann a u) gN ∧ WeakTangentialDatum Ω gN h ∧
          ∀ k, PrimitiveVector k → NoDerivativeAt Ω gD (direction k) ∧ NoDerivativeAt Ω gN (direction k) ∧
            ∀ h', h' =ᵐ[surface Ω] h → ¬ ContinuousWithinAt h' (boundary Ω) (direction k)

/-- The homogenized Dirichlet datum for the laminate `(1 + η cos(2π y₁)) I` and the input `sin(2π y₁)` on the unit ball,
near the first coordinate vector. The number `√(1 - η²)` is the first entry of the homogenized matrix. The constant `C`
depends on `η` and on the dimension. -/
def Laminate.Dirichlet.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkDirichlet d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v, DirichletData Ω (laminate d hd η) H χstar (kinkDirichlet d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        ∃ C, ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ →
          |v x 0 - (1 - √(1 - η ^ 2)) / (η * √√(1 - η ^ 2)) * axisDistance hd x| ≤ C * axisDistance hd x ^ 2

/-- The homogenized Neumann data for this laminate and the single entry `g₁₂ = sin(2π y₁)`. The entries `(1, k)` with
`k ≥ 2` have a cone, and the other entries vanish to second order. The function `h` is the homogenized Neumann datum
`∑ T_ij · ∇ gbar_ij`. It is defined up to sets of measure zero, and it has no limit at the first coordinate vector. -/
def Laminate.Neumann.Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (η : ℝ), 0 < |η| → |η| < 1 → (∃ Ω : Domain d, Ω.interior = Metric.ball 0 1) ∧
    (∃ ell, Elliptic ell (laminate d hd η)) ∧ SmoothCoefficients (laminate d hd η) ∧ SmoothDatum (kinkNeumann d hd) ∧
    ∃ χ χstar H, HasCells (laminate d hd η) χ χstar H ∧ ∀ Ω : Domain d, Ω.interior = Metric.ball 0 1 →
      ∃ gbar v h, NeumannData Ω (laminate d hd η) H χstar (kinkNeumann d hd) gbar ∧ ContinuousDatum Ω gbar v ∧
        WeakTangentialDatum Ω gbar h ∧
        ∃ C, (∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ → ∀ l k,
          |v x (l, k, 0) + (if l = ⟨0, by omega⟩ ∧ k ≠ ⟨0, by omega⟩ then
            η / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ * x k / axisDistance hd x) else 0)| ≤
              C * axisDistance hd x ^ 2) ∧
          ∀ᵐ x ∂surface Ω, 0 < x ⟨0, by omega⟩ →
            |h x 0 + η * (d - 1) / (2 * √√(1 - η ^ 2)) * (x ⟨1, by omega⟩ / axisDistance hd x)| ≤
              C * axisDistance hd x

end BoundaryLayers
