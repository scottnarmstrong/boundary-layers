/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Variational existence and reconstruction at fixed scale. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§2.1 and 5.1–5.3. Energy gradients are closed under sums, scalar
multiples and changes of representative. -/
def EnergyGradientLinear.Stmt : Prop :=
  ∀ {d m : ℕ} (D : Set (Point d)) (bc : BoundaryCondition),
    EnergyGradient bc D (0 : FluxField d m) ∧
    (∀ U V : FluxField d m, EnergyGradient bc D U → EnergyGradient bc D V →
      EnergyGradient bc D (U + V)) ∧
    (∀ (a : ℝ) (U : FluxField d m), EnergyGradient bc D U → EnergyGradient bc D (a • U)) ∧
    ∀ U V : FluxField d m, EnergyGradient bc D U → V =ᵐ[volume.restrict D] U →
      EnergyGradient bc D V

/-- PROOF §1.2, used in §§2.1, 2.2, 3.1, 3.3 and 8.1. A continuous linear load on
test gradients has a unique gradient solution, with constant `ell⁻¹`. -/
def EnergySolve.Stmt : Prop :=
  ∀ {d m : ℕ} (D : Set (Point d)) (bc : BoundaryCondition) (A : Coeff d m)
    (ell M K : ℝ), IsOpen D → Elliptic ell A → 0 ≤ K →
    SmoothCoeffNear (closure D) A →
    ScaledCoeffBound 0 1 D M A →
    ∀ ℓ : Field d m → ℝ, BoundedEnergyLoad bc D ℓ K →
      ∃ W : FluxField d m, EnergyEquation bc D A ℓ W ∧
        normLp 2 (volume.restrict D) W ≤ K / ell ∧
        ∀ V : FluxField d m, EnergyEquation bc D A ℓ V →
          V =ᵐ[volume.restrict D] W

/-- PROOF §1.2, used in §§2.1, 2.2 and 3.3. Realize an energy gradient on bounded
patches, with zero-extension trace in the Dirichlet case. -/
def EnergyReconstruct.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d)
    (bc : BoundaryCondition), 2 ≤ d → InDomainClass Ω D n →
    (bc = .dirichlet → D ≠ univ) →
    ∀ W : FluxField d m, EnergyGradient bc D W →
      ∃ u : Field d m, LocalEnergyRepresentative bc D u W

end BoundaryLayers
