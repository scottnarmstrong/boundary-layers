/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Solve

/-! Construction of the smooth periodic solver by real trigonometric Galerkin spaces. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §2 and §8. The real trigonometric spaces are finite dimensional and nested,
and consist of smooth normalized functions stable under coordinate differentiation. -/
def TorusGalerkinSpace.Stmt : Prop :=
  ∀ d m N : ℕ, FiniteDimensional ℝ (cellModes d m N) ∧
    (∀ v : Field d m, v ∈ cellModes d m N →
      CellUnknown v ∧ ∀ i, derivCoord i v ∈ cellModes d m N) ∧
    ∀ Q ≥ N, cellModes d m N ≤ cellModes d m Q

/-- PROOF §2 and §8. The finite-dimensional problems have solutions for all cutoffs. -/
def TorusGalerkinExists.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m) (F : Fin d → Field d m) (g : Field d m),
    Elliptic ell A → SmoothCoefficients A → (∀ i, TorusSmooth (F i)) → TorusSmooth g →
    ∀ N : ℕ, ∃ u : Field d m, u ∈ cellModes d m N ∧
      CellVariational A F g u (cellModes d m N : Set (Field d m))

/-- PROOF §2 and §8. A single subsequence converges uniformly globally in every
coordinate derivative. The constants bounding the sequence may depend on the order. -/
def TorusSmoothCompact.Stmt : Prop :=
  ∀ (d m : ℕ) (u : ℕ → Field d m), (∀ j, CellUnknown (u j)) →
    (∀ k : ℕ, ∃ B : ℝ, ∀ j, CellJetBound k B (u j)) →
    ∃ (s : ℕ → ℕ) (v : Field d m), StrictMono s ∧ CellUnknown v ∧
      ∀ w : List (Fin d),
        TendstoUniformly (fun j => cellDerivs w (u (s j))) (cellDerivs w v) atTop

/-- PROOF §2 and §8. A smooth subsequential limit of finite-dimensional solutions
satisfies the classical equation. -/
def TorusGalerkinLimit.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m) (F : Fin d → Field d m) (g : Field d m),
    SmoothCoefficients A → (∀ i, TorusSmooth (F i)) → CellUnknown g →
    ∀ (u : ℕ → Field d m) (s : ℕ → ℕ) (v : Field d m),
      (∀ N, u N ∈ cellModes d m N ∧
        CellVariational A F g (u N) (cellModes d m N : Set (Field d m))) →
      StrictMono s → CellUnknown v →
      (∀ w : List (Fin d),
        TendstoUniformly (fun j => cellDerivs w (u (s j))) (cellDerivs w v) atTop) →
      ∀ x, ellipticOp A v x = cellDiv F x + g x

end BoundaryLayers
