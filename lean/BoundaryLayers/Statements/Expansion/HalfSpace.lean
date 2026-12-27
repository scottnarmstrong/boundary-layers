/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates

/-! Half-space problems with a fixed normal: solvability, parameters, decay, weighted energy.
Expansion paper, (IV), Lemmas 6.2, 6.3 and 6.4. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- Existence for every normal, with bounds which do not depend on the normal. Expansion paper, (IV). -/
def Expansion.HalfSolve.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ), 2 ≤ d → 0 < ell → ∀ r : ℕ, ∃ k : ℕ, ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ C > 0,
  ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
  ∀ ν : Point d, ‖ν‖ = 1 →
  ∀ (h : Field d m) (G : Fin d → LiftFunction d m), TorusSmooth h → LiftFluxData G →
    ∃ W, HalfSolution A ν h G W ∧
      (∀ i j, MemLp (iteratedFDeriv ℝ j (phaseD ν i W)) 2 (cylinderMeasure d)) ∧
      ∀ B, CellJetBound (r + 1) B h →
        momentNorm 0 r (fun i => phaseD ν i W) ≤ C * (B + momentNorm 0 r G)

/-- Uniqueness in the energy class. Expansion paper, (IV). -/
def Expansion.HalfUnique.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ) (A : Coeff d m), 2 ≤ d → Elliptic ell A → SmoothCoefficients A →
  ∀ ν : Point d, ‖ν‖ = 1 → ∀ (h : Field d m) (G : Fin d → LiftFunction d m) (W W' : LiftFunction d m),
    (∀ i, SmoothNear (cylinder d) (G i)) →
    HalfSolution A ν h G W → HalfSolution A ν h G W' → EqOn W W' (cylinder d)

/-- The supremum and the first gradient of homogeneous solutions. Expansion paper, (4.7). -/
def Expansion.HalfSup.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ), 2 ≤ d → 0 < ell → ∃ k : ℕ, ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ C > 0,
  ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
  ∀ ν : Point d, ‖ν‖ = 1 → ∀ (h : Field d m) (W : LiftFunction d m) (B : ℝ),
    TorusSmooth h → HalfSolution A ν h 0 W →
    ((∀ y, ‖h y‖ ≤ B) → ∀ y t, 0 ≤ t → ‖W (y, t)‖ ≤ C * B) ∧
    (CellJetBound (d + 4) B h → ∀ i y t, 0 ≤ t → (1 + t) * ‖phaseD ν i W (y, t)‖ ≤ C * B)

/-- Smooth dependence on parameters. The derivatives of the solution with respect to the parameter are the solutions
for the differentiated data. Expansion paper, the rule for parameters in Section 4.3. -/
def Expansion.HalfParameter.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ) (A : Coeff d m), 2 ≤ d → Elliptic ell A → SmoothCoefficients A →
  ∀ ν : Point d, ‖ν‖ = 1 → ∀ U : Set (Point d), IsOpen U →
  ∀ (h : Point d × Point d → Value m) (G : Fin d → LayerField d m),
    SmoothNear (U ×ˢ univ) h → (∀ p ∈ U, Periodic fun y => h (p, y)) →
    (∀ i, SmoothNear (depthSet U) (G i) ∧ (∀ p ∈ U, ∀ t ≥ 0, Periodic fun y => G i (p, y, t)) ∧
      LocallyRapid U (G i)) →
    ∃ W : LayerField d m, SmoothNear (depthSet U) W ∧ (∀ p t, Periodic fun y => W (p, y, t)) ∧ ∀ p ∈ U,
      HalfSolution A ν (fun y => h (p, y)) (fun i z => G i (p, z)) (fun z => W (p, z)) ∧
      ∀ v : Point d, HalfSolution A ν (fun y => fderiv ℝ h (p, y) (v, 0))
        (fun i z => fderiv ℝ (G i) (p, z) (v, 0)) (fun z => fderiv ℝ W (p, z) (v, 0))

/-- The first layer: the limit is free, and the remainder decays on the depth `T`. Expansion paper, Lemma 6.2, for
boundary values which do not depend on a parameter. -/
def Expansion.HalfDecay.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ), 2 ≤ d → 0 < ell →
  ∀ σ r M : ℕ, ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
  ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
  ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ModeGap H σ ν T →
  ∀ (h : Field d m) (W : LiftFunction d m) (B : ℝ),
    TorusSmooth h → CellJetBound k B h → HalfSolution A ν h 0 W →
    ∃ b : Field d m, TorusSmooth b ∧ IsFree ν b ∧ CellJetBound r (C * B) b ∧
      (∀ θ, Tendsto (fun t : ℝ => W (θ - t • ν, t)) atTop (𝓝 (b θ))) ∧
      JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d) (fun z => C * B * layerWeight T M z.2)
        (fun z => W z - b (z.1 + z.2 • ν)) ∧
      ∀ i, JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d)
        (fun z => C * B * layerWeight T M z.2 / (1 + z.2)) (phaseD ν i W)

/-- The weighted energy estimate: every power of the depth costs one factor `T`. Expansion paper, (6.5). -/
def Expansion.WeightedEnergy.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ), 2 ≤ d → 0 < ell →
  ∀ σ a r : ℕ, ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
  ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
  ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ModeGap H σ ν T →
  ∀ (G : Fin d → LiftFunction d m) (W : LiftFunction d m),
    LiftFluxData G → (∀ i, RapidLift (G i)) → HalfSolution A ν 0 G W →
    (∀ i j, MemLp (fun z => z.2 ^ a • iteratedFDeriv ℝ j (phaseD ν i W) z) 2 (cylinderMeasure d)) ∧
    momentNorm a r (fun i => phaseD ν i W) ≤
      C * ∑ b ∈ Finset.range (a + 1), T ^ (a - b) * momentNorm b (r + (a - b) * σ) G

/-- Limit and remainder for zero boundary values and a source of depth `T`. Expansion paper, Lemma 6.3. -/
def Expansion.ForcedDecay.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ), 2 ≤ d → 0 < ell →
  ∀ σ r M : ℕ, ∃ k : ℕ, ∀ M₀ H : ℝ, 0 ≤ M₀ → 1 ≤ H → ∃ C > 0,
  ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
  ∀ (ν : Point d) (T : ℝ), ‖ν‖ = 1 → 1 ≤ T → ModeGap H σ ν T →
  ∀ (G : Fin d → LiftFunction d m) (W : LiftFunction d m) (Θ : ℝ),
    LiftFluxData G → (∀ i, RapidLift (G i)) → HalfSolution A ν 0 G W →
    (∀ a ≤ M + 1, momentNorm a k G ≤ Θ * T ^ ((a : ℝ) - 1 / 2)) →
    ∃ b : Field d m, TorusSmooth b ∧ IsFree ν b ∧ CellJetBound r (C * Θ) b ∧
      (∀ θ, Tendsto (fun t : ℝ => W (θ - t • ν, t)) atTop (𝓝 (b θ))) ∧
      JetBound (ContinuousLinearMap.id ℝ _) r (cylinder d) (fun z => C * Θ * layerWeight T M z.2)
        (fun z => W z - b (z.1 + z.2 • ν))

/-- The gradient at the center of a ball for an equation with a source. The source enters through its value at the
center and through its gradient, and the number `k` depends only on the dimension. Expansion paper, Lemma 6.4. -/
def Expansion.CenterGradient.Stmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∃ k : ℕ, ∀ {m : ℕ} (ell : ℝ), 0 < ell → ∀ M₀ : ℝ, 0 ≤ M₀ → ∃ C > 0,
  ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A → CoefficientBound k M₀ A →
  ∀ (s : ℝ) (z : Point d), 4 ≤ s →
  ∀ (Φ : Field d m) (X : Fin d → Field d m) (Y : Field d m) (P N N' : ℝ),
    SmoothNear (Metric.closedBall 0 s) Φ → (∀ j, SmoothNear (Metric.closedBall 0 s) (X j)) →
    SmoothNear (Metric.closedBall 0 s) Y →
    (∀ x ∈ Metric.ball (0 : Point d) s,
      ∑ i, derivCoord i (fun x => act (A (x + z)) (fun j => derivCoord j Φ x + X j x) i) x = -Y x) →
    (∀ x ∈ Metric.closedBall (0 : Point d) s,
      ‖Φ x‖ ≤ P ∧ ‖Y x‖ ≤ N ∧ ∀ j, ‖fderiv ℝ (X j) x‖ ≤ N) →
    (∀ i ≤ k, ∀ x ∈ Metric.ball (0 : Point d) 2,
      ‖iteratedFDeriv ℝ i Y x‖ ≤ N' ∧ ∀ j, ‖iteratedFDeriv ℝ i (X j) x‖ ≤ N') →
    ∀ i, ‖derivCoord i Φ 0‖ ≤ C * (P / s + ∑ j, ‖X j 0‖ + s * N + N')

/-- Cell problems whose data depend smoothly on a parameter. Expansion paper, (II) and the rule for parameters in
Section 4.3. -/
def Expansion.CellParameter.Stmt : Prop :=
  ∀ {d m : ℕ} (ell : ℝ) (A : Coeff d m), 2 ≤ d → Elliptic ell A → SmoothCoefficients A →
  ∀ U : Set (Point d), IsOpen U → ∀ (F : Fin d → TwoScale d m) (g : TwoScale d m),
    (∀ i, SmoothNear (U ×ˢ univ) (F i) ∧ ∀ p ∈ U, Periodic fun y => F i (p, y)) →
    SmoothNear (U ×ˢ univ) g → (∀ p ∈ U, CellUnknown fun y => g (p, y)) →
    ∃ w : TwoScale d m, SmoothNear (U ×ˢ univ) w ∧ ∀ p ∈ U,
      (CellUnknown (fun y => w (p, y)) ∧
        ∀ y, ellipticOp A (fun y => w (p, y)) y = cellDiv (fun i y => F i (p, y)) y + g (p, y)) ∧
      ∀ v : Point d, CellUnknown (fun y => fderiv ℝ w (p, y) (v, 0)) ∧
        ∀ y, ellipticOp A (fun y => fderiv ℝ w (p, y) (v, 0)) y =
          cellDiv (fun i y => fderiv ℝ (F i) (p, y) (v, 0)) y + fderiv ℝ g (p, y) (v, 0)

end BoundaryLayers
