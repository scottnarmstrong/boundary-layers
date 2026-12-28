/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Phase
public import BoundaryLayers.Statements.Main.Points
import BoundaryLayers.Proofs.Regularity.Theorems
import all BoundaryLayers.Proofs.Regularity.Order.Budgets
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import BoundaryLayers.Proofs.Regularity.PhaseExpansion.Main

/-! Coefficient bounds for the kernel expansions. -/

open Set MeasureTheory

namespace BoundaryLayers.PhaseExpansionProof

private theorem estimate_mono {d : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Point d → Point d → W} {C C' : ℕ → ℕ → ℝ}
    (h : PhaseExpansion C K) (hC : ∀ l s, C l s ≤ C' l s) : PhaseExpansion C' K := by
  refine ⟨h.1, fun k hk => ?_, h.2.2⟩
  obtain ⟨β, hβ, hp, h0, hb, hd⟩ := h.2.1 k hk
  refine ⟨β, hβ, hp, h0, fun l s ω r y hw ho hr hr' => (hb l s ω r y hw ho hr hr').trans ?_, hd⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC l s) (by positivity)) (by positivity)

private theorem kernel_estimate {D m : ℕ} {ι : Type} [Fintype ι]
    {IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
      BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop} (hD : 1 ≤ D)
    (hP : RegPhaseExpansion.Stmt) (hS : StructureEstimate ι D m IsData) :
    KernelPhaseEstimate ι D m IsData := by
  obtain ⟨o, c, hP⟩ := hP D hD
  obtain ⟨ord, hS⟩ := hS
  let budget (l s : ℕ) := (Finset.range (o l s)).sup fun j =>
    (Finset.range (o l s)).sup (ord j)
  refine ⟨budget, fun ell => ?_⟩
  obtain ⟨C, hS⟩ := hS ell
  refine ⟨fun l s M => |c l s| * ∑ j ∈ Finset.range (o l s), ∑ N ∈ Finset.range (o l s),
    Order.budgetSum (fun t => C j N t) M, ?_⟩
  intro M A χ χstar H hEll hSmooth hBounds hCells
  let M' (i : ℕ) : ℝ := Order.coeffBudget A i
  have hM' (i : ℕ) : CoefficientBound i (M' i) A := Order.budget_bound (hBounds i)
  obtain ⟨e, he⟩ := exists_frame D
  obtain ⟨K₀, B, K, hc, hK, hEq⟩ := hS M' A χ χstar H e hEll hSmooth hM' hCells he
  refine ⟨K, hc, estimate_mono (hP _ _ e K₀ B K he hK) (fun l s => ?_), hEq⟩
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun N hN => ?_) (abs_nonneg _))
  have hOrd : ord j N ≤ budget l s :=
    (Finset.le_sup hN).trans
      (Finset.le_sup (f := fun j => (Finset.range (o l s)).sup (ord j)) hj)
  have hLe := Order.budget_le (hBounds (budget l s)) hOrd
  change |C j N (Order.coeffBudget A (ord j N))| ≤
    ∑ t ∈ Finset.range (⌈M (budget l s)⌉₊ + 1), |C j N t|
  have hmem : Order.coeffBudget A (ord j N) ∈ Finset.range (⌈M (budget l s)⌉₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hLe)
  exact Finset.single_le_sum (f := fun t : ℕ => |C j N t|) (fun t _ => abs_nonneg (C j N t)) hmem

end BoundaryLayers.PhaseExpansionProof

namespace BoundaryLayers

public theorem PointExpansion.Kernels.main :
    PointExpansion.Kernels.Stmt := by
  intro D m hD hm
  exact ⟨PhaseExpansionProof.kernel_estimate hD RegPhaseExpansion.proof (Structure.Dirichlet.proof D m hD hm),
    PhaseExpansionProof.kernel_estimate hD RegPhaseExpansion.proof (Structure.Neumann.proof D m hD hm)⟩

end BoundaryLayers
