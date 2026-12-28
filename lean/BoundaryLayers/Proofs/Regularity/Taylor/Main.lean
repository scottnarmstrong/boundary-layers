/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Structure
public import BoundaryLayers.Proofs.Regularity.Taylor.Boundary
public import BoundaryLayers.Proofs.Regularity.Main
public import BoundaryLayers.Proofs.Regularity.Order.Dirichlet
public import BoundaryLayers.Proofs.Regularity.Order.Neumann

import BoundaryLayers.Proofs.Regularity.MainStructure.Structure
import all BoundaryLayers.Proofs.Regularity.Order.Budgets
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore

/-! Taylor expansions at Diophantine normals. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Taylor

private def order (D : ℕ) (σ : ℝ) (r : ℕ → ℕ → ℕ) (l : ℕ) : ℕ :=
  (Finset.range (l + 2)).sup (fun i => max (r i 0) (r i (decay D σ l)))

private theorem table_budget {D m : ℕ} {σ M : ℝ} {A : Coeff (D + 1) m}
    {r : ℕ → ℕ → ℕ} {l : ℕ} (hA : CoefficientBound (order D σ r l) M A)
    (C : ℕ → ℕ → ℝ → ℝ) :
    kernelTable D σ l (fun i N => C i N (Order.coeffBudget A (r i N))) ≤
      kernelTable D σ l (fun i N => Order.budgetSum (fun t => C i N t) M) := by
  apply Finset.sum_le_sum
  intro i hi
  have horder : max (r i 0) (r i (decay D σ l)) ≤ order D σ r l :=
    Finset.le_sup (f := fun i => max (r i 0) (r i (decay D σ l))) hi
  have hb (N : ℕ) (hN : r i N ≤ order D σ r l) :
      |C i N (Order.coeffBudget A (r i N))| ≤ |Order.budgetSum (fun t => C i N t) M| := by
    rw [abs_of_nonneg (Order.budgetSum_nonneg _ _)]
    exact Finset.single_le_sum (f := fun t : ℕ => |C i N t|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Order.budget_le hA hN)))
  exact add_le_add (hb 0 ((le_max_left _ _).trans horder))
    (hb _ ((le_max_right _ _).trans horder))

private theorem of_structure {D m : ℕ} (hD : 1 ≤ D) {I : Type} [Fintype I]
    {IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) I → (Point (D + 1) → Vec I) → Prop}
    (hS : StructureEstimate I D m IsData) : DiophantineEstimate I D m IsData := by
  obtain ⟨r, hr⟩ := hS
  intro σ hσ
  refine ⟨order D σ r, fun Ω ell => ?_⟩
  obtain ⟨C, C', hC, hC', hBoundary⟩ := boundary_estimate D hD Ω
  obtain ⟨B, hB⟩ := hr ell
  let c (l : ℕ) (M : ℝ) := kernelTable D σ l (fun i N => Order.budgetSum (fun t => B i N t) M)
  refine ⟨fun l M => C l * c l M, fun S ψ l M => C' S ψ l * c l M, ?_⟩
  intro κ A g χ χstar H gbar v hκ hκ1 hEll hA hg hCells hData hv
  obtain ⟨e, he⟩ := exists_frame D
  let M₀ (i : ℕ) : ℝ := Order.coeffBudget A i
  have hM₀ (i : ℕ) : CoefficientBound i (M₀ i) A := by
    obtain ⟨M, _, hM⟩ := finiteCoefficient hA i
    exact Order.budget_bound hM
  obtain ⟨K₀, P, K, _, hK, hEq⟩ := hB M₀ A χ χstar H e hEll hA hM₀ hCells he
  obtain ⟨G, hG, hGbound⟩ := hBoundary I (fun i N => B i N (M₀ (r i N))) e K₀ P K he hK
    g gbar v hg hv (hEq Ω g gbar hg hData) κ σ hκ hκ1 hσ
  refine ⟨G, hG, fun l M hM => ?_⟩
  have hc := table_budget (σ := σ) hM B
  have hCmono : C l * kernelTable D σ l (fun i N => B i N (M₀ (r i N))) ≤ C l * c l M :=
    mul_le_mul_of_nonneg_left hc (hC l)
  have hCmono' S ψ :
      C' S ψ l * kernelTable D σ l (fun i N => B i N (M₀ (r i N))) ≤ C' S ψ l * c l M :=
    mul_le_mul_of_nonneg_left hc (hC' S ψ l)
  refine ⟨fun x₀ hx₀ x hx => ((hGbound l).1 x₀ hx₀ x hx).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCmono (by positivity)) (by positivity))
      (Real.sqrt_nonneg _)
  · intro U S ψ hψ hcompact hSU
    have hb := (hGbound l).2 U S ψ hψ hcompact hSU
    have hn := LocalForm.chartNorm_nonneg hψ.isOpen hψ.smooth hg hcompact hSU (l + 1)
    refine ⟨fun j hj y hy => (hb.1 j hj y hy).trans ?_,
      fun hconv y₀ hy₀ hd y hy => (hb.2 hconv y₀ hy₀ hd y hy).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCmono' S ψ) (by positivity)) hn
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCmono' S ψ) (by positivity)) (by positivity)) hn

/-- The boundary data have uniform Taylor expansions at Diophantine normals. -/
public theorem _root_.BoundaryLayers.PointExpansion.Diophantine.of_inputs (hSD : Structure.Dirichlet.Stmt)
    (hSN : Structure.Neumann.Stmt) : PointExpansion.Diophantine.Stmt := by
  intro D m hD hm
  exact ⟨of_structure hD (hSD D m hD hm), of_structure hD (hSN D m hD hm)⟩

end BoundaryLayers.Taylor
