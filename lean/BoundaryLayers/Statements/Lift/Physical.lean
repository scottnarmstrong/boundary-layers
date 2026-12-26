/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Boundary

/-! Physical realization and uniform estimates for smooth profiles. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

/-- PROOF §§6.3 and 7.2–7.4. The affine pullback transports every gradient row
and the homogeneous equation. The two signs in the depth and flux agree with
the outward normal convention, for every offset and phase. -/
def LiftLeafCalculus.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m), SmoothCoefficients A →
    ∀ (n s : Point d) (a : ℝ), ‖n‖ = 1 →
    ∀ v : LiftFunction d m, SmoothNear (cylinder d) v →
    let u := liftLeaf n a s v
    let B : Coeff d m := fun x => A (x + s)
    let z : Point d → Point d × ℝ := fun x =>
      (x + (a - inner ℝ x n) • n + s, a - inner ℝ x n)
    SmoothNear {x | inner ℝ x n ≤ a} u ∧
    (∀ i x, inner ℝ x n ≤ a → derivCoord i u x = liftDeriv n i v (z x)) ∧
    (∀ i x, inner ℝ x n ≤ a → flux B u i x = liftFlux A n v i (z x)) ∧
    (∀ x ∈ halfSpace n a,
      ellipticOp B u x = -(∑ i, liftDeriv n i (liftFlux A n v i) (z x))) ∧
    (∀ x, inner ℝ x n = a → u x = v (x + s, 0) ∧
      conormal B n u x = ∑ i, n i • liftFlux A n v i (x + s, 0)) ∧
    (∀ j x, inner ℝ x n ≤ a →
      ‖iteratedFDeriv ℝ (j + 1) u x‖ ≤
        (d : ℝ) * ∑ i, ‖iteratedFDeriv ℝ j (liftDeriv n i v) (z x)‖)

/-- PROOF §§6.3 and 7.2–7.3. Pointwise and depth-integrated supremum estimates
from the projected energy jets. Constants and sufficient energy orders depend
on `d,m,r`; the energy order is `r+d+3`. The depth measure is inward. -/
def LiftGradSlab.Stmt : Prop :=
  ∀ (d r m : ℕ), ∃ C > 0,
    ∀ (n : Point d) (v : LiftFunction d m), LiftClass n v →
    (∀ i θ t, 0 ≤ t →
      ‖iteratedFDeriv ℝ r (liftDeriv n i v) (θ, t)‖ ≤ C * liftGradJet n v (r + d + 3)) ∧
    (∀ i,
      let s : ℝ → ℝ := fun t =>
        sSup (Set.range (fun θ : Point d => ‖iteratedFDeriv ℝ r (liftDeriv n i v) (θ, t)‖))
      Integrable (fun t => s t ^ 2) (volume.restrict (Ioi 0)) ∧
        (∫ t in Ioi (0 : ℝ), s t ^ 2) ≤ (C * liftGradJet n v (r + d + 3)) ^ 2)

/-- PROOF §§6.3 and 7.2–7.3. The coefficient order is `2*d+6`.
The constant uses `d,m,ℓ,M`. -/
def LiftDirichletValue.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (n : Point d), ‖n‖ = 1 →
      ∀ (g : Field d m) (v : LiftFunction d m) (B : ℝ),
        DirichletLift A n g v → (∀ θ, ‖g θ‖ ≤ B) →
        ∀ θ t, 0 ≤ t → ‖v (θ, t)‖ ≤ C * B

/-- PROOF §§6.3 and 7.2–7.3. The coefficient order is `2*d+6`.
The constant uses `d,m,ℓ,M`. The datum order is `d+4`. -/
def LiftDirichletGradient.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (n : Point d), ‖n‖ = 1 →
      ∀ (g : Field d m) (v : LiftFunction d m) (B : ℝ),
        TorusSmooth g → CellJetBound (d + 4) B g → DirichletLift A n g v →
        ∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ, t)‖ ≤ C * B / (1 + t)

/-- PROOF §§6.3 and 7.2–7.3. The coefficient order is `2*d+6`.
The constant uses `d,m,ℓ,M`. The datum order is `d+4`. -/
def LiftNeumannGradient.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (n : Point d), Diophantine n →
      ∀ (f : Fin d → Fin d → Field d m) (v : LiftFunction d m) (B : ℝ),
        (∀ i j, TorusSmooth (f i j) ∧ CellJetBound (d + 4) B (f i j)) →
        NeumannLift A n (liftTangentDatum n f) v →
        ∀ i θ t, 0 ≤ t → ‖liftDeriv n i v (θ, t)‖ ≤ C * B / (1 + t)

/-- PROOF §7.6. For a fixed smooth Dirichlet trace, the boundary projected-gradient
trace is continuous through all unit normals, in the uniform phase norm.
This identifies the representative at a bad normal from nearby good normals. -/
def LiftDirichletTraceContinuous.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 1 ≤ m →
    ∀ (A : Coeff d m) (ℓ : ℝ), SmoothCoefficients A → Elliptic ℓ A →
    ∀ (g : Field d m), TorusSmooth g →
    ∀ (n : Point d) (v : LiftFunction d m), ‖n‖ = 1 → DirichletLift A n g v →
    ∀ ε > 0, ∃ δ > 0, ∀ (n' : Point d) (v' : LiftFunction d m),
      ‖n'‖ = 1 → ‖n' - n‖ < δ → DirichletLift A n' g v' →
      ∀ i θ, ‖liftDeriv n' i v' (θ, 0) - liftDeriv n i v (θ, 0)‖ < ε

end BoundaryLayers
