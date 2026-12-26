/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Data.Comparison
public import BoundaryLayers.Defs.Dio.Kappa
public import BoundaryLayers.Defs.Cell.Solve

/-! Difference at two good normals, in shared ambient coordinates. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §7.5. The full direction and coefficient errors, the primitive, and the
natural excess conormal. Qualitative decay is from §7.3. All phases are boundary phases. -/
def DataDifferenceEquation.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (n₁ n₂ : Point d) (u₁ u₂ : LiftFunction d m) (κ η : ℝ),
    SmoothCoefficients A → ‖n₁‖ = 1 → ‖n₂‖ = 1 → 0 < κ → κ ≤ 1 → 0 < η → η < 1 →
    LiftClass n₁ u₁ → LiftEquation A n₁ u₁ →
    LiftClass n₂ u₂ → LiftEquation A n₂ u₂ →
    (∀ j J, ∃ B > 0, DataProfileJet n₁ u₁ κ η j J B) →
    let W := u₁ - u₂
    let H := dataDiffSource A n₁ n₂ u₁
    let K := dataSourcePrimitive H
    let X := dataBulkCorrection A n₁ n₂ u₁
    let F := fun i => liftFlux A n₂ W i + X i
    LiftClass n₂ W ∧ LiftFluxData X ∧
    (∀ θ t, 0 ≤ t → Integrable (fun τ => H (θ, τ)) (volume.restrict (Ioi t))) ∧
    (∀ θ t, 0 < t → liftDerivs [none] K (θ, t) = H (θ, t) ∧
      dataLiftDiv n₂ F (θ, t) = 0) ∧
    CellUnknown (dataFaceFlux n₂ F) ∧
    ∀ θ, dataFaceFlux n₂ F θ =
      dataFaceFlux n₁ (liftFlux A n₁ u₁) θ - dataFaceFlux n₂ (liftFlux A n₂ u₂) θ +
        dataFaceFlux (n₂ - n₁) (liftFlux A n₁ u₁) θ - K (θ, 0)

/-- PROOF §7.5. Bulk weighted estimates and the two phase derivatives of the extra
face flux needed for the Fourier extension. The constant uses d, m, s, η, M and B. -/
def DataDifferenceBounds.Stmt : Prop :=
  ∀ (d m : ℕ) (s η M B : ℝ), 0 < s → s < 1 → 0 < η → η < 1 →
    0 ≤ M → 0 ≤ B → ∃ C > 0,
    ∀ (A : Coeff d m) (n₁ n₂ : Point d) (u : LiftFunction d m) (κ : ℝ),
      SmoothCoefficients A → CoefficientBound 3 M A →
      ‖n₁‖ = 1 → ‖n₂‖ = 1 → 0 < κ → κ ≤ 1 → LiftClass n₁ u →
      (∀ j J, ∃ B' > 0, DataProfileJet n₁ u κ η j J B') →
      DataProfileJet n₁ u κ η 3 4 B →
      let H := dataDiffSource A n₁ n₂ u
      let K := dataSourcePrimitive H
      let X := dataBulkCorrection A n₁ n₂ u
      (∀ θ t, 0 ≤ t → Integrable (fun τ => H (θ, τ)) (volume.restrict (Ioi t))) ∧
      (∀ i θ t, 0 ≤ t →
        ‖dataDiffFlux A n₁ n₂ u i (θ, t)‖ + ‖K (θ, t)‖ +
          (1 + t) * ‖H (θ, t)‖ ≤
          C * ‖n₁ - n₂‖ * κ ^ (-η) * (1 + κ * t) ^ (-2 : ℝ)) ∧
      DataWeightedFluxBound s X (C * ‖n₁ - n₂‖ * κ ^ (-(η + s / 2))) ∧
      CellJetBound 2 (C * ‖n₁ - n₂‖ * κ ^ (-η))
        (fun θ => dataFaceFlux (n₂ - n₁) (liftFlux A n₁ u) θ - K (θ, 0))

/-- PROOF §7.5. Solenoidal extension of any smooth mean-zero face flux at a good
normal. The constant uses only the dimensions and s, and the loss uses the receiving normal. -/
def DataConormalExtension.Stmt : Prop :=
  ∀ (d m : ℕ) (s : ℝ), 0 < s → s < 1 → ∃ C > 0,
    ∀ (n : Point d) (κ B : ℝ),
      ‖n‖ = 1 → 0 < κ → κ ≤ 1 → 0 ≤ B →
      (∀ z : Fin d → ℤ, z ≠ 0 → κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
      ∀ h : Field d m, CellUnknown h → CellJetBound 2 B h →
      ∃ Z : Fin d → LiftFunction d m, LiftFluxData Z ∧
        (∀ θ t, 0 < t → dataLiftDiv n Z (θ, t) = 0) ∧ dataFaceFlux n Z = h ∧
        DataWeightedFluxBound s Z (C * κ ^ (-s / 2) * B)

/-- PROOF §7.5. The constant depends on d, m, ℓ, M, s and the supplied power-estimate
constant. Phase differentiations preserve the matched conormal. The first depth
derivative of the source controls the normal second derivative on the unit strip. -/
def DataForcedTrace.Stmt : Prop :=
  ∀ (d m : ℕ) (ℓ M s P : ℝ), 2 ≤ d → 0 < m → 0 < s → s < 1 → 0 < P →
    ∃ C > 0, ∀ (A : Coeff d m) (n : Point d) (bc : BoundaryCondition),
      Elliptic ℓ A → SmoothCoefficients A → CoefficientBound 1 M A → ‖n‖ = 1 →
      (∀ (G : Fin d → LiftFunction d m) (v : LiftFunction d m),
        LiftFluxData G → LiftForced bc A n 0 G v →
        MemLp (liftStack G) 2 (liftPowerMeasure d (s - 1)) →
        LpBound 2 (liftPowerMeasure d (s - 1)) (liftStack (fun i => liftDeriv n i v))
          (P * normLp 2 (liftPowerMeasure d (s - 1)) (liftStack G))) →
      ∀ (G : Fin d → LiftFunction d m) (v : LiftFunction d m) (B : ℝ),
        LiftFluxData G → LiftForced bc A n 0 G v → DataWeightedFluxBound s G B →
        LpBound 2 (torus d) (fun θ => liftStack (fun i => liftDeriv n i v) (θ, 0)) (C * B)

/-- PROOF §§6.5, 7.5 and 7.6. The same finite coefficient order works for every system
size. The constants depend on d, m, ℓ, M and γ. The first bound includes bad D normals. -/
def DataLayerTrace.Stmt : Prop :=
  ∀ (d : ℕ) (γ : ℝ), 2 ≤ d → 0 < γ → ∃ k : ℕ, 1 < k ∧
  ∀ (m : ℕ) (ℓ M : ℝ), 0 < m → ∃ C > 0,
  ∀ (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m),
    Elliptic ℓ A → SmoothCoefficients A → CoefficientBound k M A →
    HasCells A χ χstar H →
    (∀ n V, DirichletLayers A χstar n V ∨ NeumannLayers A H χstar n V →
      ∀ i j β θ, ‖liftDeriv n i (V j β) (θ, 0)‖ ≤ C) ∧
    ∀ n₁ n₂ V₁ V₂, 0 < dioKappa n₁ → 0 < dioKappa n₂ →
      ((DirichletLayers A χstar n₁ V₁ ∧ DirichletLayers A χstar n₂ V₂) ∨
       (NeumannLayers A H χstar n₁ V₁ ∧ NeumannLayers A H χstar n₂ V₂)) →
      ∀ j β, LpBound 2 (torus d)
        (fun θ => liftStack (fun i z =>
          liftDeriv n₁ i (V₁ j β) z - liftDeriv n₂ i (V₂ j β) z) (θ, 0))
        (C * ‖n₁ - n₂‖ * (min (dioKappa n₁) (dioKappa n₂)) ^ (-γ))

end BoundaryLayers
