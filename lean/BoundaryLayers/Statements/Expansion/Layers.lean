/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates

/-! The layers over one piece of the boundary. Expansion paper, Lemma 4.1 and Propositions 6.1 and 6.5. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- The operator `R` maps layer fields to layer fields and gains the factor `q/T`. Expansion paper, Lemma 4.1 (i). -/
def Expansion.DefectBound.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω), 2 ≤ d → ∀ H : ℝ, 1 ≤ H → ∀ σ r : ℕ, ∃ C > 0,
  ∀ (q : ℝ) (S : Set (Point d)) (ν : Point d) (T : ℝ), FrozenPiece Ω q H σ S ν T →
  ∀ F : LayerField d m, IsLayerField col S F → ∀ i,
    IsLayerField col S (defect col (q ^ 4) ν i F) ∧
    (∀ B : ℝ → ℝ, LayerBound col (q ^ 3 * T) (r + 1) B F →
      LayerBound col (q ^ 3 * T) r (fun t => C * (q / T) * B t) (defect col (q ^ 4) ν i F)) ∧
    ∀ B B' : ℝ → ℝ, LayerBound col (q ^ 3 * T) (r + 1) B F →
      (∀ l, LayerBound col (q ^ 3 * T) (r + 1) B' (frozenD ν l F)) →
      ∀ l, LayerBound col (q ^ 3 * T) r (fun t => C * (q / T) * (B' t + q ^ 4 * B t))
        (frozenD ν l (defect col (q ^ 4) ν i F))

/-- The operator `R` preserves rapid decay. -/
def Expansion.DefectRapid.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (S : Set (Point d)), 2 ≤ d → S ⊆ Ω.boundary → IsClosed S →
  ∀ (ε : ℝ) (ν : Point d) (F : LayerField d m), RapidLayer col S F → ∀ i,
    RapidLayer col S (defect col ε ν i F) ∧ RapidLayer col S (frozenD ν i F)

/-- The values of a free function on the curved boundary vary on the length `q³T`. Expansion paper,
Lemma 4.1 (ii). -/
def Expansion.FreeTrace.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω), 2 ≤ d → ∀ H : ℝ, 1 ≤ H → ∀ σ r : ℕ, ∃ C > 0,
  ∀ (q : ℝ) (S : Set (Point d)) (ν : Point d) (T : ℝ), FrozenPiece Ω q H σ S ν T →
  ∀ (b : Point d × Point d → Value m) (B : ℝ), IsTraceField col S b →
    (∀ p ∈ col.region, IsFree ν fun y => b (p, y)) →
    JetBound (slowScale d (Point d) (q ^ 3 * T)) r (col.region ×ˢ univ) (fun _ => B) b →
    JetBound ((q ^ 3 * T) • ContinuousLinearMap.id ℝ (Point d)) r col.region (fun _ => C * B)
      fun p => b (col.foot p, (q ^ 4)⁻¹ • col.foot p)

/-- The physical gradient, multiplied by `ε`, acts on a layer as `D + R`. Expansion paper, (2.6). -/
def Expansion.LayerChain.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω), 2 ≤ d →
  ∀ (ε : ℝ) (ν : Point d) (S : Set (Point d)) (F : LayerField d m), 0 < ε → IsLayerField col S F →
  ∀ x ∈ Ω.interior, Ω.dist x < 5 * col.radius / 8 → ∀ i,
    let z := (col.foot x, ε⁻¹ • x, Ω.dist x / ε)
    ε • derivCoord i (fun x => F (col.foot x, ε⁻¹ • x, Ω.dist x / ε)) x =
      frozenD ν i F z + defect col ε ν i F z

/-- One step of the recursion on a piece has at most one solution. The boundary values and the previous functions of the
two solutions have to agree only where the layers live. -/
def Expansion.LayerUnique.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∀ (ε : ℝ) (ν : Point d), ‖ν‖ = 1 →
    ∀ (h h' : Point d × Point d → Value m) (Z₀ Z₀' : LayerField d m) (Q₀ Q₀' : Fin d → LayerField d m)
      (W Z W' Z' : LayerField d m) (Q Q' : Fin d → LayerField d m) (b b' : Point d × Point d → Value m),
      EqOn h h' (col.region ×ˢ univ) → SmoothNear (layerSet col) Z₀ → SmoothNear (layerSet col) Z₀' →
      EqOn Z₀ Z₀' (layerSet col) → (∀ i, EqOn (Q₀ i) (Q₀' i) (layerSet col)) →
      LayerStep col A ε ν h Z₀ Q₀ W Z Q b → LayerStep col A ε ν h' Z₀' Q₀' W' Z' Q' b' →
      EqOn W W' (layerSet col) ∧ EqOn Z Z' (layerSet col) ∧ (∀ i, EqOn (Q i) (Q' i) (layerSet col)) ∧
        EqOn b b' (col.region ×ˢ univ)

/-- The first layer on a piece. Expansion paper, Lemma 6.2. -/
def Expansion.LayerFirst.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ (σ r M : ℕ), ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (q : ℝ) (S : Set (Point d)) (ν : Point d) (T : ℝ), FrozenPiece Ω q H σ S ν T →
    ∀ (h : Point d × Point d → Value m) (Θ : ℝ), IsTraceField col S h →
      JetBound (slowScale d (Point d) (q ^ 3 * T)) k (col.region ×ˢ univ) (fun _ => Θ) h →
      ∃ (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m),
        LayerStep col A (q ^ 4) ν h 0 0 W Z Q b ∧ RapidLayer col S Z ∧ (∀ i, RapidLayer col S (Q i)) ∧
        IsTraceField col S b ∧ (∀ p ∈ col.region, IsFree ν fun y => b (p, y)) ∧
        JetBound (slowScale d (Point d) (q ^ 3 * T)) r (col.region ×ˢ univ) (fun _ => C * Θ) b ∧
        StepBounds col ν (q ^ 3 * T) T r M (C * Θ) Z Q

/-- The next layer on a piece is smaller by the factor `q`. Expansion paper, Proposition 6.5. -/
def Expansion.LayerNext.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ (σ r M : ℕ), ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (q : ℝ) (S : Set (Point d)) (ν : Point d) (T : ℝ), FrozenPiece Ω q H σ S ν T →
    ∀ (Z₀ : LayerField d m) (Q₀ : Fin d → LayerField d m) (Θ : ℝ),
      RapidLayer col S Z₀ → (∀ i, RapidLayer col S (Q₀ i)) →
      StepBounds col ν (q ^ 3 * T) T k (M + 4) Θ Z₀ Q₀ →
      ∃ (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m),
        LayerStep col A (q ^ 4) ν 0 Z₀ Q₀ W Z Q b ∧ RapidLayer col S Z ∧ (∀ i, RapidLayer col S (Q i)) ∧
        IsTraceField col S b ∧ (∀ p ∈ col.region, IsFree ν fun y => b (p, y)) ∧
        JetBound (slowScale d (Point d) (q ^ 3 * T)) r (col.region ×ˢ univ) (fun _ => C * q * Θ) b ∧
        StepBounds col ν (q ^ 3 * T) T r M (C * q * Θ) Z Q

/-- All layers of one piece. The first one has the boundary values `h`, the others have zero boundary values, and
the layer number `n` has the size `q^n`. Expansion paper, Proposition 6.1. -/
def Expansion.LayerColumn.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : SmoothDomain d) (col : Collar Ω) (ell : ℝ), 2 ≤ d → 0 < ell →
    ∀ (σ n r M : ℕ), ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
    ∀ (q : ℝ) (S : Set (Point d)) (ν : Point d) (T : ℝ), FrozenPiece Ω q H σ S ν T →
    ∀ (h : Point d × Point d → Value m) (Θ : ℝ), IsTraceField col S h →
      JetBound (slowScale d (Point d) (q ^ 3 * T)) k (col.region ×ˢ univ) (fun _ => Θ) h →
      ∃ (W Z : ℕ → LayerField d m) (Q : ℕ → Fin d → LayerField d m) (b : ℕ → Point d × Point d → Value m),
        ∀ j ≤ n, LayerStep col A (q ^ 4) ν (if j = 0 then h else 0) (previous 0 Z j) (previous 0 Q j)
            (W j) (Z j) (Q j) (b j) ∧
          RapidLayer col S (Z j) ∧ (∀ i, RapidLayer col S (Q j i)) ∧
          IsTraceField col S (b j) ∧ (∀ p ∈ col.region, IsFree ν fun y => b j (p, y)) ∧
          JetBound (slowScale d (Point d) (q ^ 3 * T)) r (col.region ×ˢ univ) (fun _ => C * q ^ j * Θ) (b j) ∧
          StepBounds col ν (q ^ 3 * T) T r M (C * q ^ j * Θ) (Z j) (Q j)

end BoundaryLayers
