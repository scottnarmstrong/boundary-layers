/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Layer

/-! Two-normal reciprocity in moving coordinates and dual tests of the face. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

/-- NOTE §6. Smooth solvability for either of the actual input types at a good
normal. Used by PhaseDirichletPair and PhaseNeumannPair. -/
def PhaseInputSolve.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ), 2 ≤ d → 0 < m → 0 < ell →
    ∀ (A : Coeff d m) (n : Point d), SmoothCoefficients A → Elliptic ell A →
      Diophantine n →
      (∀ g : Field d m, TorusSmooth g → ∃ v, PhaseSolves A n (.inl g) v) ∧
      (∀ w : Fin d → Fin d → Field d m, (∀ i j, TorusSmooth (w i j)) →
        ∃ v, PhaseSolves A n (.inr w) v)

/-- NOTE §6. The cross-normal Green pairing, controlled by norms of opposite orders.
The coefficient order depends on d,s and the constant also on m,M.
Used by PhaseDirichletPair and PhaseNeumannPair. -/
def PhaseCrossPair.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), 2 ≤ d → ∃ r : ℕ, ∀ (m : ℕ) (M : ℝ), 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m), SmoothCoefficients A → CoefficientBound r M A →
    ∀ (n n' : Point d) (v w : LiftFunction d m) (B B' : ℝ),
      Diophantine n → Diophantine n' →
      LiftClass n v → LiftEquation A n v →
      LiftClass n' w → LiftEquation (adjoint A) n' w →
      PhaseLayerBound (s + 1) n v B → PhaseLayerBound (-s) n' w B' →
      |phasePair (traceFlux A n v) (fun y => w (y, 0)) -
        phasePair (fun y => v (y, 0)) (traceFlux (adjoint A) n' w)| ≤
        C * B * B' * ‖n - n'‖

/-- NOTE §6. Dual test for the fixed Dirichlet datum and the true face flux.
The order depends on d; the constant also on m,ell,M. Used by TraceDirichletLipschitz. -/
def PhaseDirichletPair.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ),
    0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (g : Field d m) (B : ℝ),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound k M A →
      TorusSmooth g → CellJetBound (k + 1) B g →
      ∀ (n n' : Point d) (v v' : LiftFunction d m),
        Diophantine n → Diophantine n' → DirichletLift A n g v → DirichletLift A n' g v' →
        TorusSmooth (traceFlux A n v - traceFlux A n' v') ∧
        LpBound 2 (torus d) (traceFlux A n v) (C * B) ∧
        ∀ φ : Field d m, TorusSmooth φ →
          |phasePair (traceFlux A n v - traceFlux A n' v') φ| ≤
            C * B * ‖n - n'‖ * normLp 2 (torus d) φ

/-- NOTE §6. Dual test for fixed tangential primitives and the true tangential trace.
The order depends on d; the constant also on m,ell,M. Used by TraceNeumannLipschitz. -/
def PhaseNeumannPair.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ),
    0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (g : Fin d → Fin d → Field d m) (B : ℝ),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound k M A →
      (∀ i j, TorusSmooth (g i j) ∧ CellJetBound (k + 1) B (g i j)) →
      ∀ (n n' : Point d) (v v' : LiftFunction d m),
        Diophantine n → Diophantine n' →
        NeumannLift A n (liftTangentDatum n g) v →
        NeumannLift A n' (liftTangentDatum n' g) v' →
        TorusSmooth (traceTangents n v - traceTangents n' v') ∧
        LpBound 2 (torus d) (traceTangents n v) (C * B) ∧
        ∀ φ : Point d → Vec (NeumannIndex d m), TorusSmooth φ →
          |phasePair (traceTangents n v - traceTangents n' v') φ| ≤
            C * B * ‖n - n'‖ * normLp 2 (torus d) φ

end BoundaryLayers
