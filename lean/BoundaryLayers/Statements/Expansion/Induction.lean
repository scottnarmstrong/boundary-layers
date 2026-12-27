/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Stages

/-! The simultaneous estimates for all functions in the recursion, the terms, and the equation of the expansion.
Expansion paper, Sections 7 and 8. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- Step 1 of the induction: the layers of order `j` in a recursion up to the order `L`, if the interior functions of
all orders smaller than `j` are bounded. Expansion paper, proof of Proposition 7.1. -/
def Expansion.StageLayers.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ L σ j r M : ℕ, j ≤ L →
    ∃ k : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ) (C₀ : ℝ), 0 ≤ M₀ → 0 < C₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
      IsCorrector A χ →
    ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L k H Hs σ P →
    ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ E, IsExpansion col A χ f g (q ^ 4) L P E →
    (∀ i < j, InteriorBounds Ω q i k (C₀ * N * q ^ i) E) →
    ∀ α, P.birth α ≤ j → PieceBounds col q j r M (C * N * q ^ j) E α

/-- Step 2: the boundary values of `v_j`, extended along the normals. The constants do not depend on the bounds `Hs`
for the weights, which are not used. Expansion paper, (7.5). -/
def Expansion.StageTrace.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω), 2 ≤ d →
    ∀ (L : ℕ) (H : ℝ) (σ j r : ℕ), j ≤ L → ∀ C₀ : ℝ, 0 < C₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ q ∈ Ioo 0 q₀, ∀ (Hs : ℕ → ℝ) (P : Patches d), Admissible col q L H Hs σ P →
    ∀ (E : Fields d m P) (Θ : ℝ), (∀ α, P.birth α ≤ j → PieceBounds col q j r 0 (C₀ * Θ) E α) →
    ∀ (p : Point d) (s : ℝ), p ∈ col.region →
      (s = q ^ 3 ∨ ∃ β, j < P.birth β ∧ s = q ^ 3 * P.scale β ∧
        ∃ p' ∈ P.support Ω β, Dist.dist (col.foot p) p' ≤ q ^ 2 / 2) →
      JetBound (s • ContinuousLinearMap.id ℝ (Point d)) r {p} (fun _ => C * Θ)
        fun p => ∑ α with P.birth α ≤ j, E.b α j (col.foot p, (q ^ 4)⁻¹ • col.foot p)

/-- Step 3: the cell functions of order `j ≥ 1`. Expansion paper, (7.6). -/
def Expansion.StageCells.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ L σ j r : ℕ, 1 ≤ j → j ≤ L →
    ∃ k : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ) (C₀ : ℝ), 0 ≤ M₀ → 0 < C₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
      IsCorrector A χ →
    ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L k H Hs σ P →
    ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ E, IsExpansion col A χ f g (q ^ 4) L P E →
    InteriorBounds Ω q (j - 1) k (C₀ * N * q ^ (j - 1)) E →
    ∀ x ∈ closure Ω.interior, ∀ s, IsLength Ω q P (j - 1) x s →
      PointBound r s x (C * N * q ^ (j - 1) * (q ^ 4 / s ^ 2)) (E.c j) ∧
      ∀ i, PointBound r s x (C * N * q ^ (j - 1) * (q ^ 4 / s ^ 2)) (E.Pc j i)

/-- Steps 2 to 6 of the induction: the interior functions of order `j`, if the layers of order `j` and the interior
functions of order `j - 1` are bounded. Expansion paper, proof of Proposition 7.1. -/
def Expansion.StageInterior.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ L σ j r : ℕ, j ≤ L →
    ∃ k : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ) (C₀ : ℝ), 0 ≤ M₀ → 0 < C₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
      IsCorrector A χ →
    ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L k H Hs σ P →
    ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ E, IsExpansion col A χ f g (q ^ 4) L P E →
    (∀ α, P.birth α ≤ j → PieceBounds col q j k 0 (C₀ * N * q ^ j) E α) →
    (1 ≤ j → InteriorBounds Ω q (j - 1) k (C₀ * N * q ^ (j - 1)) E) →
    InteriorBounds Ω q j r (C * N * q ^ j) E

/-- The two identities for the fluxes follow from the recursion alone, without bounds. The first one is the solvability
condition for the next cell problem. Expansion paper, (7.4). -/
def Expansion.FluxFacts.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ) (A : Coeff d m) (χ : Corrector d m), 2 ≤ d →
    Elliptic ell A → SmoothCoefficients A → IsCorrector A χ →
    ∀ (f g : TwoScale d m) (ε : ℝ) (J : ℕ) (P : Patches d) (E : Fields d m P), SmoothDatum f →
      IsExpansion col A χ f g ε J P E → ∀ j ≤ J, FluxIdentities Ω f ε j E

/-- All estimates of the recursion. Expansion paper, Proposition 7.1. -/
def Expansion.RecursionBounds.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ L σ r M : ℕ, ∃ k : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ), 0 ≤ M₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
      IsCorrector A χ →
    ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L k H Hs σ P →
    ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ E, IsExpansion col A χ f g (q ^ 4) L P E →
    ∀ j ≤ L, InteriorBounds Ω q j r (C * N * q ^ j) E ∧ FluxIdentities Ω f (q ^ 4) j E ∧
      ∀ α, P.birth α ≤ j → PieceBounds col q j r M (C * N * q ^ j) E α

/-- The terms of the expansion and the last cell function. The terms are smooth up to the boundary. Expansion paper,
Lemma 8.1. -/
def Expansion.TermBounds.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ L a σ : ℕ, ∃ k : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ), 0 ≤ M₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
      IsCorrector A χ →
    ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L k H Hs σ P →
    ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ E, IsExpansion col A χ f g (q ^ 4) L P E →
    ∀ j ≤ L,
      (∃ V : Field d m, SmoothNear (closure Ω.interior) V ∧
        EqOn V (term col (q ^ 4) P E j) (closure Ω.interior)) ∧
      (∀ p ∈ Ω.boundary, term col (q ^ 4) P E j p = if j = 0 then g (p, (q ^ 4)⁻¹ • p) else 0) ∧
      ∀ u : Field d m, (u = term col (q ^ 4) P E j ∨ (u = fun x => E.K (j + 1) (x, (q ^ 4)⁻¹ • x)) ∨
          u = fun x => (1 - col.η (Ω.dist x / q ^ 4)) • E.K (j + 1) (x, (q ^ 4)⁻¹ • x)) →
        ∀ x ∈ Ω.interior, ‖u x‖ ≤ C * N * q ^ j ∧ ∀ i, 1 ≤ i → i ≤ a →
          (q ^ 4 + Ω.dist x) * (q ^ 4) ^ (i - 1) * ‖iteratedFDeriv ℝ i u x‖ ≤ C * N * q ^ j

/-- The equation for the expansion without its last interior cell function. Expansion paper, Lemma 8.2. The function
`w` is smooth in the open domain. -/
def Expansion.Residual.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ L r σ : ℕ, 2 ≤ L → ∃ k : ℕ, ∀ (M₀ H : ℝ) (Hs : ℕ → ℝ), 0 ≤ M₀ → ∃ C > 0, ∃ q₀ > 0,
    ∀ (A : Coeff d m) (χ : Corrector d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
      IsCorrector A χ →
    ∀ q ∈ Ioo 0 q₀, ∀ P, AdmissibleTo col q L k H Hs σ P →
    ∀ (f g : TwoScale d m) (N : ℝ), SmoothDatum f → SmoothDatum g → DataBound Ω k N f → BoundaryDataBound col k N g →
    ∀ E, IsExpansion col A χ f g (q ^ 4) L P E →
    let w : Field d m := fun x => approximation col (q ^ 4) L P E x -
      (1 - col.η (Ω.dist x / q ^ 4)) • E.K (L + 1) (x, (q ^ 4)⁻¹ • x)
    (∃ w' : Field d m, SmoothNear (closure Ω.interior) w' ∧ EqOn w' w (closure Ω.interior)) ∧
    (∀ p ∈ Ω.boundary, w p = g (p, (q ^ 4)⁻¹ • p)) ∧
    ∀ i ≤ r, ∀ x ∈ Ω.interior, (q ^ 4) ^ i * ‖iteratedFDeriv ℝ i (fun x =>
      (q ^ 4) ^ 2 • (f (x, (q ^ 4)⁻¹ • x) - ellipticOp (oscillating A (q ^ 4)) w x)) x‖ ≤ C * N * q ^ (L + 1)

/-- The functions of the recursion up to the order `J` do not depend on the pieces of higher order: a recursion for an
extended family contains one for the given family, with the same terms. Expansion paper, Section 8.3. -/
def Expansion.Restriction.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (A : Coeff d m) (χ : Corrector d m) (f g : TwoScale d m)
    (ε : ℝ) (J L : ℕ) (P P' : Patches d), J ≤ L → Extends J P P' →
    ∀ E' : Fields d m P', IsExpansion col A χ f g ε L P' E' →
      ∃ E : Fields d m P, IsExpansion col A χ f g ε J P E ∧ ∀ j ≤ J, term col ε P E j = term col ε P' E' j

end BoundaryLayers
