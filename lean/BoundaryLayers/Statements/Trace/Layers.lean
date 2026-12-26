/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Trace.Faces

/-! Lipschitz dependence of the true layer outputs on the unit outer normal. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BoundaryLayers

/-- NOTE §2. A fixed Dirichlet trace gives Lipschitz dependence of the outward flux.
The coefficient and datum orders depend only on d; the constant also uses m,ell,M.
Used by TraceCellDirichlet. -/
def TraceDirichletLipschitz.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (g : Field d m) (B : ℝ)
      (V : Point d → LiftFunction d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A →
      TorusSmooth g → CellJetBound (k + 1) B g →
      (∀ n, Diophantine n → DirichletLift A n g (V n)) →
      ∀ n n', Diophantine n → Diophantine n' →
        LpBound 2 (torus d) (traceFlux A n (V n)) (C * B) ∧
        LpBound 2 (torus d) (traceFlux A n (V n) - traceFlux A n' (V n'))
          (C * B * ‖n - n'‖)

/-- NOTE §2. Fixed tangential primitives give Lipschitz dependence of all tangential
derivatives of the trace. The coefficient and datum orders depend only on d; the
constant also uses m,ell,M. Used by TraceCellNeumann. -/
def TraceNeumannLipschitz.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (w : Fin d → Fin d → Field d m) (B : ℝ)
      (V : Point d → LiftFunction d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A →
      (∀ i j, TorusSmooth (w i j) ∧ CellJetBound (k + 1) B (w i j)) →
      (∀ n, Diophantine n → NeumannLift A n (liftTangentDatum n w) (V n)) →
      ∀ n n', Diophantine n → Diophantine n' →
        LpBound 2 (torus d) (traceTangents n (V n)) (C * B) ∧
        LpBound 2 (torus d) (traceTangents n (V n) - traceTangents n' (V n'))
          (C * B * ‖n - n'‖)

/-- NOTE §2. Uniform Lipschitz flux bounds for the adjoint Dirichlet columns.
The coefficient order depends only on d, the constant also on m,ell,M.
Used by TraceDirichletDataPairs. -/
def TraceCellDirichlet.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (χstar : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A →
      IsCorrector (adjoint A) χstar →
      ∀ n n' V V', Diophantine n → Diophantine n' →
        DirichletLayers A χstar n V → DirichletLayers A χstar n' V' →
        ∀ j β, LpBound 2 (torus d) (traceFlux (adjoint A) n (V j β)) C ∧
          LpBound 2 (torus d)
            (traceFlux (adjoint A) n (V j β) - traceFlux (adjoint A) n' (V' j β))
            (C * ‖n - n'‖)

/-- NOTE §2. Uniform Lipschitz tangential trace bounds for the adjoint Neumann columns.
The coefficient order depends only on d, the constant also on m,ell,M.
Used by TraceNeumannDataPairs. -/
def TraceCellNeumann.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < m → 0 < ell → 0 ≤ M →
    ∃ C > 0, ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A → HasCells A χ χstar H →
      ∀ n n' V V', NeumannLayers A H χstar n V → NeumannLayers A H χstar n' V' →
        ∀ j β, LpBound 2 (torus d) (traceTangents n (V j β)) C ∧
          LpBound 2 (torus d) (traceTangents n (V j β) - traceTangents n' (V' j β))
            (C * ‖n - n'‖)

end BoundaryLayers
