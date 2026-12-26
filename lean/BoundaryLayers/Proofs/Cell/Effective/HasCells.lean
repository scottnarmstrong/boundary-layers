/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Cell.Effective.EffectiveEnergy

import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Assembly of the cell data used in SZ17 L491–509 and AKMP L1030–1032. -/

open scoped BigOperators

noncomputable section

namespace BoundaryLayers

private theorem bounded_entries {d m : ℕ}
    {A : Coeff d m} (hA : SmoothCoefficients A) :
    ∃ M ≥ 0, CoefficientBound 0 M A := by
  classical
  have bounds (a : Fin d × Fin d × Fin m × Fin m) :
      ∃ B ≥ 0, CellJetBound 0 B (fun x => A x a.1 a.2.1 a.2.2.1 a.2.2.2) := by
    let f (x : Point d) := A x a.1 a.2.1 a.2.2.1 a.2.2.2
    have hf : TorusSmooth f :=
      ⟨hA.2 _ _ _ _, fun x z => congrArg (fun H => H a.1 a.2.1 a.2.2.1 a.2.2.2) (hA.1 x z)⟩
    exact (TorusSmoothData.proof d f hf).2 0
  choose B hB₀ hB using bounds
  refine ⟨∑ a, B a, Finset.sum_nonneg fun a _ => hB₀ a, ?_⟩
  intro r hr y _ i j α β
  obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
  rw [norm_iteratedFDeriv_zero]
  exact (hB (i, j, α, β) [] le_rfl y).trans
    (Finset.single_le_sum (fun a _ => hB₀ a) (Finset.mem_univ (i, j, α, β)))

public theorem CellHasCells.of_inputs (hAdj : CellAdjointCoefficients.Stmt)
    (hCorrectors : CellCorrectors.Stmt) (hDefect : CellFluxDefect.Stmt) :
    CellHasCells.Stmt := by
  intro d m ell A hEll hA
  have hEllstar := (hAdj d m ell A).1 hEll
  have hAstar := (hAdj d m ell A).2.1 hA
  obtain ⟨χ, hχ, huniq⟩ := hCorrectors d m ell A hEll hA
  obtain ⟨χstar, hχstar, huniqstar⟩ := hCorrectors d m ell (adjoint A) hEllstar hAstar
  obtain ⟨M, hM, hB⟩ := bounded_entries hA
  obtain ⟨K, hK, hk⟩ := CellHomogenizedEnergy.of_inputs hDefect d m ell M hEll.1 hM
  have hEnergy := hk A χ hEll hA hB hχ
  let H := effective A χ
  have hlower y ξ := (hEnergy y ξ).1
  refine ⟨χ, χstar, H, ?_, hlower⟩
  refine ⟨hχ, hχstar, huniq, huniqstar, ?_, ?_, rfl, ?_, ?_⟩
  · intro i k α β
    exact EffectiveCell.integrable_cell
      (EffectiveCell.continuous_columnFlux hDefect hA hχ (k, β) (i, α))
  · intro i k α β
    exact EffectiveCell.integrable_cell
      (EffectiveCell.continuous_columnFlux hDefect hAstar hχstar (k, β) (i, α))
  · exact CellAdjointEffective.of_inputs hAdj hDefect d m A χ χstar hA hχ hχstar
  · let c := min ell K⁻¹
    have hc : 0 < c := lt_min hEll.1 (inv_pos.mpr hK)
    have hcK : K ≤ c⁻¹ := le_inv_of_le_inv₀ hc (min_le_right ell K⁻¹)
    refine ⟨c, hc, ⟨hc, ?_⟩, ?_⟩
    · intro y ξ
      have hn : 0 ≤ gradientNormSq ξ :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun α _ => sq_nonneg (ξ i α)
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ell K⁻¹) hn).trans (hlower y ξ),
        (hEnergy y ξ).2.trans (mul_le_mul_of_nonneg_right hcK hn)⟩
    · intro n hn
      exact (EffectiveCell.normal_inverse d m ell H hEll.1 hlower n hn).1

end BoundaryLayers
