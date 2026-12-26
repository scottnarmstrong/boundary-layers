/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Data.Surface

/-! Surface consequences of the two-point estimate. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§6.5, 7.6 and 8.3. Slow tangential sizes extend continuously and
periodically in the fast variable. The torus is a probability space. -/
def DataInputSizes.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
  ∀ {ι : Type} [Fintype ι] (g : BoundaryInput d ι), SmoothDatum g →
    HasBoundaryC1Sizes Ω g ∧ BddAbove (c1Size Ω g '' cell d) ∧
    Continuous (c1Size Ω g) ∧ Periodic (c1Size Ω g) ∧
    (∀ θ, 0 ≤ c1Size Ω g θ) ∧
    Integrable (fun θ => (c1Size Ω g θ) ^ 2) (torus d) ∧ rmsC1 Ω g ≤ supC1 Ω g

/-- PROOF §7.6. A formula on the good locus is measurable for surface integration.
The value elsewhere may be arbitrary. The pointwise bound gives the essential bound. -/
def DataMeasurableFromPairs.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
  ∀ {ι : Type} [Fintype ι] (u : Point d → Vec ι) (γ B : ℝ),
    0 < γ → 0 ≤ B → DataTwoPointBound Ω γ u B →
    MemLp u ⊤ (surface Ω) ∧ ∀ᵐ x ∂surface Ω, ‖u x‖ ≤ B

/-- PROOF §7.6. Local mollification for the chart step. The constant depends
on the dimension, p and the radius. The larger chart ball is the only input region. -/
def DataLocalMollify.Stmt : Prop :=
  ∀ (n : ℕ) (p R : ℝ), 2 ≤ p → 0 < R → ∃ C > 0,
    ∀ {ι : Type} [Fintype ι] (u : Point n → Vec ι) (w : Point n → ℝ)
      (S : Set (Point n)) (B : ℝ), 0 ≤ B →
      let μ := volume.restrict (Metric.ball (0 : Point n) (2 * R))
      let ν := volume.restrict (Metric.ball (0 : Point n) R)
      MemLp u ⊤ μ → LpBound p μ w B → (∀ᵐ x ∂μ, x ∈ S) →
      (∀ x ∈ S, ∀ y ∈ S, ‖u x - u y‖ ≤ dist x y * (w x + w y)) →
      ∃ v : ℕ → Point n → Vec ι, (∀ j, ContDiff ℝ ∞ (v j)) ∧
        (∀ j, LpBound p ν (fderiv ℝ (v j)) (C * B)) ∧
        (∀ j, LpBound p ν (v j) (normLp p μ u)) ∧
        (∀ j, MemLp (v j - u) 2 ν) ∧
        Tendsto (fun j => normLp 2 ν (v j - u)) atTop (𝓝 0)

/-- PROOF §7.6. Chart mollification followed by a fixed partition of unity gives
smooth ambient functions. The constant depends on the domain, target dimension,
p and γ. Convergence in L² suffices for the weak identity. -/
def DataChartMollify.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
  ∀ {ι : Type} [Fintype ι] (p γ : ℝ), 2 ≤ p → 0 < γ → γ * p < (d : ℝ) - 1 →
    ∃ C > 0, ∀ (u : Point d → Vec ι) (B : ℝ), 0 ≤ B → DataTwoPointBound Ω γ u B →
      ∃ v : ℕ → Point d → Vec ι, (∀ j, SmoothNear (boundary Ω) (v j)) ∧
        (∀ j, LpBound p (surface Ω) (v j) (C * B) ∧
          LpBound p (surface Ω) (dataClassicalTangent Ω (v j)) (C * B)) ∧
        (∀ j, MemLp (v j - u) 2 (surface Ω)) ∧
        Tendsto (fun j => normLp 2 (surface Ω) (v j - u)) atTop (𝓝 0)

/-- PROOF §7.6. Close the surface Green identity from smooth functions with bounded
Lp derivatives. Use weak L² compactness and convex combinations for p ≥ 2. -/
def DataWeakFromSmooth.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
  ∀ {ι : Type} [Fintype ι] (p B : ℝ), 2 ≤ p → 0 ≤ B →
    ∀ (u : Point d → Vec ι) (v : ℕ → Point d → Vec ι),
      (∀ j, SmoothNear (boundary Ω) (v j)) →
      (∀ j, LpBound p (surface Ω) (v j) B ∧
        LpBound p (surface Ω) (dataClassicalTangent Ω (v j)) B) →
      (∀ j, MemLp (v j - u) 2 (surface Ω)) →
      Tendsto (fun j => normLp 2 (surface Ω) (v j - u)) atTop (𝓝 0) →
      BoundaryWOneBound Ω p u (2 * B)

/-- PROOF §§6.4 and 7.6. Smooth Morrey in graph coordinates. The constant
depends on Ω, p and the number of components. There is no derivative of order two
of the input on the right. -/
def DataSmoothMorrey.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
  ∀ {ι : Type} [Fintype ι] (p : ℝ), 2 ≤ p → (d : ℝ) - 1 < p →
    ∃ C > 0, ∀ u : Point d → Vec ι, SmoothNear (boundary Ω) u →
      MemLp u (exponent p) (surface Ω) ∧
      MemLp (dataClassicalTangent Ω u) (exponent p) (surface Ω) ∧
      DataHolderBound Ω (1 - ((d : ℝ) - 1) / p) u
        (C * (normLp p (surface Ω) u +
          normLp p (surface Ω) (dataClassicalTangent Ω u)))

/-- PROOF §§6.4 and 7.6. A quantitative continuous representative for a requested
Hölder order, equal to the input at every good point. The constant depends on the
domain, target dimension, α and γ. All Hölder orders give the same boundary values. -/
def DataHolderFromPairs.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
  ∀ {ι : Type} [Fintype ι] (α γ : ℝ), 0 < α → α < 1 →
    0 < γ → γ < min (1 / 2) (1 - α) →
    ∃ C > 0, ∀ (u : Point d → Vec ι) (B : ℝ), 0 ≤ B → DataTwoPointBound Ω γ u B →
      ∃ v, v =ᵐ[surface Ω] u ∧
        (∀ x ∈ boundary Ω, 0 < boundaryKappa Ω x → v x = u x) ∧ DataHolderBound Ω α v (C * B)

/-- PROOF §§7.6 and 8.3. Reduce a finite Sobolev exponent on a finite surface.
The constant depends on the surface and both exponents. -/
def DataSobolevLower.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ p q : ℝ, 1 ≤ q → q ≤ p →
  ∃ C > 0, ∀ {ι : Type} [Fintype ι] (u : Point d → Vec ι) (B : ℝ),
    BoundaryWOneBound Ω p u B → BoundaryWOneBound Ω q u (C * B)

/-- PROOF §7.6, AKMP L261 and SZ16 L357–364. A single L² approximating
sequence with bounded first derivatives suffices for every fractional order.
The constant depends on the domain, target dimension and s. -/
def DataFractionalFromSmooth.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ {ι : Type} [Fintype ι] (s : ℝ),
    0 < s → s < 1 → ∃ C > 0, ∀ (u : Point d → Vec ι)
      (v : ℕ → Point d → Vec ι) (B : ℝ), 0 ≤ B →
      (∀ j, SmoothNear (boundary Ω) (v j)) →
      (∀ j, LpBound 2 (surface Ω) (v j) B ∧
        LpBound 2 (surface Ω) (dataClassicalTangent Ω (v j)) B) →
      (∀ j, MemLp (v j - u) 2 (surface Ω)) →
      Tendsto (fun j => normLp 2 (surface Ω) (v j - u)) atTop (𝓝 0) →
      BoundaryWsOneBound Ω s u (C * B)

end BoundaryLayers
