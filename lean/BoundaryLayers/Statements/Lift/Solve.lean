/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Cylinder
public import BoundaryLayers.Defs.Lift.Boundary
public import BoundaryLayers.Defs.Cell.Solve

/-! Existence of smooth forced lifts on the finite projected energy class. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §§7.1, 7.2, 7.4 and 7.5. Smooth forced solvability with a bound at order
`r` from coefficient order `r`, trace order `r+1` and volume order `r`.
The constant depends on `d,m,ℓ,M,r`. -/
def LiftForcedSolve.Stmt : Prop :=
  ∀ (d r : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound r M A →
    ∀ (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
      (bc = .conormal → Diophantine n) →
    ∀ (g : Field d m) (G : Fin d → LiftFunction d m),
      TorusSmooth g → (bc = .conormal → g = 0) → LiftFluxData G →
    ∃ v : LiftFunction d m, LiftForced bc A n g G v ∧
      ∀ B : ℝ, CellJetBound (r + 1) B g →
        liftGradJet n v r ≤ C *
          (B + ∑ i, ∑ j : Fin (r + 1),
            normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val (G i)))

/-- PROOF §§7.1, 7.2 and 7.5. Tangential divergence has a compact-depth
solenoidal extension. The norms through order `r` use the datum jet through
order `r+1`; the constants depend on `d,m,r`. -/
def LiftTangentExtension.Stmt : Prop :=
  ∀ (d m : ℕ), ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧
    ∀ n : Point d, ‖n‖ = 1 →
    ∀ f : Fin d → Fin d → Field d m, (∀ i j, TorusSmooth (f i j)) →
    ∃ Z : Fin d → LiftFunction d m, LiftFluxData Z ∧
      (∀ i θ t, 1 ≤ t → Z i (θ, t) = 0) ∧
      (∀ θ t, 0 < t → (∑ i, liftDeriv n i (Z i) (θ, t)) = 0) ∧
      (∀ θ, (∑ i, n i • Z i (θ, 0)) = liftTangentDatum n f θ) ∧
      ∀ (r : ℕ) (B : ℝ), (∀ i j, CellJetBound (r + 1) B (f i j)) →
        (∑ i, ∑ j : Fin (r + 1),
          normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val (Z i))) ≤ C r * B

/-- PROOF §§7.1 and 7.5. At a good normal, a smooth mean-free conormal and a
smooth square-integrable volume flux give an all-orders projected energy solution.
The displayed flux is the given volume flux; the boundary excess is `h`. -/
def LiftConormalSolve.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 1 ≤ m →
    ∀ (A : Coeff d m) (ℓ : ℝ), SmoothCoefficients A → Elliptic ℓ A →
    ∀ n : Point d, Diophantine n →
    ∀ (h : Field d m) (G : Fin d → LiftFunction d m),
      CellUnknown h → LiftFluxData G →
    ∃ v : LiftFunction d m, LiftClass n v ∧
      (∀ θ t, 0 < t →
        (∑ i, liftDeriv n i (fun z => liftFlux A n v i z - G i z) (θ, t)) = 0) ∧
      Integrable (fun θ => v (θ, 0)) (torus d) ∧
      average (fun θ => v (θ, 0)) = 0 ∧
      (∀ θ, (∑ i, n i • (liftFlux A n v i (θ, 0) - G i (θ, 0))) = h θ)

/-- PROOF §§6.3–6.5 and 7.1. Exact Dirichlet family for the adjoint cell columns,
including rational unit normals. -/
def LiftDirichletLayers.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 1 ≤ m →
    ∀ (A : Coeff d m) (ℓ : ℝ) (χstar : Corrector d m),
      SmoothCoefficients A → Elliptic ℓ A → IsCorrector (adjoint A) χstar →
    ∀ n : Point d, ‖n‖ = 1 → ∃ V, DirichletLayers A χstar n V

/-- PROOF §§6.3–6.5 and 7.1. Exact normalized Neumann family for the adjoint
cell columns. The effective adjoint flux identity supplies mean compatibility. -/
def LiftNeumannLayers.Stmt : Prop :=
  ∀ (d m : ℕ), 2 ≤ d → 1 ≤ m →
    ∀ (A : Coeff d m) (ℓ : ℝ) (χ χstar : Corrector d m) (H : Tensor d m),
      SmoothCoefficients A → Elliptic ℓ A → HasCells A χ χstar H →
    ∀ n : Point d, Diophantine n → ∃ V, NeumannLayers A H χstar n V

/-- PROOF §§6.3, 7.2, 7.3 and 7.5. The bound through order `r` is uniform
at coefficient order `r`, with constant depending on `d,m,ℓ,M,r`. -/
def LiftHomogeneousEnergy.Stmt : Prop :=
  ∀ (d r : ℕ), 2 ≤ d →
    ∀ (m : ℕ) (ℓ M : ℝ), 0 < ℓ → 0 ≤ M →
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ℓ A → SmoothCoefficients A →
      CoefficientBound r M A →
    ∀ (n : Point d), ‖n‖ = 1 →
      (∀ (g : Field d m) (v : LiftFunction d m) (B : ℝ),
        TorusSmooth g → CellJetBound (r + 1) B g → DirichletLift A n g v →
        liftGradJet n v r ≤ C * B) ∧
      (Diophantine n →
        ∀ (f : Fin d → Fin d → Field d m) (v : LiftFunction d m) (B : ℝ),
          (∀ i j, TorusSmooth (f i j) ∧ CellJetBound (r + 1) B (f i j)) →
          NeumannLift A n (liftTangentDatum n f) v → liftGradJet n v r ≤ C * B)

end BoundaryLayers
