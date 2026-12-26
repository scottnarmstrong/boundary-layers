/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Solve

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- Uniform bounds on derivative-invariant test spaces for the solve of PROOF §2 and §8.
The constant depends only on `d,m,k,ell,M`. -/
def TorusVariationalBounds.Stmt : Prop :=
  ∀ (d m k : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (F : Fin d → Field d m) (g : Field d m) (B : ℝ),
      Elliptic ell A → SmoothCoefficients A → CoefficientBound k M A →
      (∀ i, TorusSmooth (F i) ∧ CellJetBound k B (F i)) →
      TorusSmooth g → CellJetBound k B g →
      ∀ (V : Submodule ℝ (Field d m)) (u : Field d m),
        (∀ v : Field d m, v ∈ V → CellUnknown v ∧ ∀ i, derivCoord i v ∈ V) →
        u ∈ V → CellVariational A F g u (V : Set (Field d m)) →
        ∀ w : List (Fin d), w.length ≤ k → cellGradNorm (cellDerivs w u) ≤ C * B

end BoundaryLayers
