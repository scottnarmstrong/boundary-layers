/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Energy

/-! Quantitative half-cylinder decay for good normals. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§7.1, 7.3 and 7.5. The required energy order depends only on
`d,r,P,η`. Only the order-zero coefficient bound is used. The constant
depends on those parameters and `m,ℓ,M` and the two data bounds. -/
def LiftDecay.Stmt : Prop :=
  ∀ (d r P : ℕ) (η : ℝ), 2 ≤ d → 0 < η → η < 1 →
    ∃ R : ℕ, ∀ (m : ℕ) (ℓ M B L : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound 0 M A →
    ∀ (n : Point d) (κ : ℝ), ‖n‖ = 1 → 0 < κ → κ ≤ 1 →
      (∀ z : Fin d → ℤ, z ≠ 0 →
        κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
    ∀ v : LiftFunction d m, LiftClass n v → LiftEquation A n v →
      liftGradJet n v R ≤ B →
      (∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ, t)‖ ≤ L / (1 + t)) →
    ∃ c : Value m,
      (∀ j ≤ r, ∀ i θ t, 0 ≤ t →
        ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, t)‖ ≤
          C * (1 + t) ^ (η - 1) * (1 + κ * t) ^ (-(P : ℝ))) ∧
      (∀ j ≤ r, ∀ θ t, 0 ≤ t →
        ‖iteratedFDeriv ℝ j (fun z => v z - c) (θ, t)‖ ≤
          C * κ ^ (-η) * (1 + κ * t) ^ (-(P : ℝ))) ∧
      (∀ j ≤ r, ∀ i θ t, 0 ≤ t →
        ‖iteratedFDeriv ℝ j (liftDerivs [some i] v) (θ, t)‖ ≤
          C * κ ^ (-η) * (1 + κ * t) ^ (-(P : ℝ)))

/-- PROOF §7.3. The tail scale is `κ⁻¹`. The constant depends on
`d,m,ℓ,M,P,B`, with coefficient order zero and the displayed energy order. -/
def LiftTailEnergy.Stmt : Prop :=
  ∀ (d P : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M B : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound 0 M A →
    ∀ (n : Point d) (κ : ℝ), ‖n‖ = 1 → 0 < κ → κ ≤ 1 →
      (∀ z : Fin d → ℤ, z ≠ 0 →
        κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
    ∀ v : LiftFunction d m, LiftClass n v → LiftEquation A n v →
      liftGradJet n v (8 * (P + 1) + d + 6) ≤ B →
    ∀ T : ℝ, 0 ≤ T →
      LpBound 2 ((cylinderMeasure d).restrict {z | T < z.2})
        (liftStack (fun i => liftDeriv n i v)) (C * (1 + κ * T) ^ (-(P : ℝ)))

/-- PROOF §§7.1 and 7.3. Upgrade a homogeneous finite-energy solution
to the bounded and full phase-gradient class in the main definitions.
At a good normal the all-orders projected energy already suffices. -/
def LiftNeumannClass.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 1 ≤ m →
    ∀ (A : Coeff d m) (ℓ : ℝ), SmoothCoefficients A → Elliptic ℓ A →
    ∀ n : Point d, Diophantine n →
    ∀ (v : LiftFunction d m), LiftClass n v → LiftEquation A n v →
      MemLp v ⊤ (cylinderMeasure d) ∧
        (∀ i, MemLp (fun (z : Point d × ℝ) => fderiv ℝ v z (basis i, 0))
          2 (cylinderMeasure d))

/-- PROOF §§7.3 and 7.5. Local interpolation from a small tail norm and high
global energy jets. The constants and required jet order depend only on
`d,j` and the interpolation loss. The constant also uses `m`. -/
def LiftSlabInterpolation.Stmt : Prop :=
  ∀ (d j : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ k : ℕ, ∀ m : ℕ, ∃ C > 0,
    ∀ (n : Point d) (v : LiftFunction d m), LiftClass n v →
    ∀ (T B : ℝ), 0 ≤ T → 0 ≤ B → liftGradJet n v k ≤ B →
    let μ := (cylinderMeasure d).restrict {z | T < z.2 ∧ z.2 < T + 1}
    (∀ i θ, ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, T)‖ ≤
      C * (normLp 2 μ (liftStack (fun i => liftDeriv n i v))) ^ (1 - ε) * B ^ ε) ∧
    ∀ L : ℝ, 0 ≤ L →
      (∀ i θ t, T ≤ t → t ≤ T + 1 → ‖liftDeriv n i v (θ, t)‖ ≤ L) →
      ∀ i θ, ‖iteratedFDeriv ℝ j (liftDeriv n i v) (θ, T)‖ ≤ C * L ^ (1 - ε) * B ^ ε

/-- PROOF §§6.5, 7.3. The phase-independent Dirichlet limit agrees with the
canonical boundary average. The outward adjoint affine solution uses slope
`-t` in the inward depth coordinate. -/
def LiftDirichletTailFormula.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
    SmoothCoefficients A → HasCells A χ χstar H →
    ∀ n : Point d, Diophantine n →
    ∀ (g : Field d m) (u : LiftFunction d m) (V : CylinderCorrector d m) (c : Value m),
      DirichletLift A n g u → DirichletLayers A χstar n V →
      (∀ δ > 0, ∃ T : ℝ, ∀ θ t, T ≤ t → ‖u (θ, t) - c‖ ≤ δ) →
      (∀ δ > 0, ∃ T : ℝ, ∀ i k β θ t, T ≤ t →
        ‖liftDeriv n i u (θ, t)‖ ≤ δ ∧ ‖liftDeriv n i (V k β) (θ, t)‖ ≤ δ) →
      Integrable (dirichletIntegrand A H χstar V n g) (torus d) ∧
        c = average (dirichletIntegrand A H χstar V n g)

end BoundaryLayers
