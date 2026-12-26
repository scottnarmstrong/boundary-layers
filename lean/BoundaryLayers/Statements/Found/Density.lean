/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Gradient density and the compact tests for localized duality. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.2, used in §§2.1–2.2, 3.1 and 5.1–5.3. A smooth finite-H¹ field
with the required trace has its gradient in the compact-test completion. -/
def SmoothEnergyMembership.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
    2 ≤ d → InDomainClass Ω D n → ∀ (bc : BoundaryCondition) (u : Field d m),
    SmoothNear (closure D) u →
    (Bornology.IsBounded D ∨
      (MemLp u 2 (volume.restrict D) ∧ MemLp (gradVec u) 2 (volume.restrict D))) →
    (bc = .dirichlet → EqOn u 0 (frontier D)) →
    EnergyGradient bc D (gradVec u)

/-- PROOF §§1.2, 2.1–2.2 and 5.1–5.2. A smooth field gives its local weak
gradient and, for zero Dirichlet values, the weak gradient of its zero extension. -/
def SmoothLocalEnergy.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
    2 ≤ d → InDomainClass Ω D n → ∀ (bc : BoundaryCondition) (u : Field d m),
    SmoothNear (closure D) u → (bc = .dirichlet → EqOn u 0 (frontier D)) →
    LocalEnergyRepresentative bc D u (gradVec u)

/-- PROOF §§6.2 and 8.1. Identify the stacked weak gradient with the component
fields used by the main weak Neumann predicate. -/
def MainWeakGradientBridge.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (u : Field d m) (W : FluxField d m),
    HasWeakGradientOn Ω.interior u W ↔ HasWeakGradient Ω u (fluxRow W)

/-- PROOF §§2.2 and 3.1–3.3. In a nonempty bounded open test region, interior
smooth tests are dense in L². The mean-zero option preserves compatibility exactly. -/
def CompactTestDensity.Stmt : Prop :=
  ∀ {d m : ℕ} (U : Set (Point d)), IsOpen U → U.Nonempty → Bornology.IsBounded U →
    ∀ (meanZero : Bool) (u : Field d m), MemLp u 2 (volume.restrict U) →
    (meanZero = true → (∫ x in U, u x) = 0) →
    ∃ φ : ℕ → Field d m,
      (∀ j, EnergyTest .dirichlet U (φ j) ∧
        MemLp (φ j) 2 (volume.restrict U) ∧
        (meanZero = true → (∫ x in U, φ j x) = 0)) ∧
      Tendsto (fun j => normLp 2 (volume.restrict U) (φ j - u)) atTop (𝓝 0)

end BoundaryLayers
