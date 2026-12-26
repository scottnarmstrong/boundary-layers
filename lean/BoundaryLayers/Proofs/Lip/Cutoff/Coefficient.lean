/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.UniformInputs
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Transport and dilation of the coefficient jet, PROOF §2.
Periodicity is the cell convention of SZ16 L486–507. -/

open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- Transport to the reference cell and apply the linear chain rule. -/
public theorem LipCoefficientRescale.proof : LipCoefficientRescale.Stmt := by
  intro d m k M A hM hA hk ε r hε hr i j α β l hl x _
  let f : Point d → ℝ := fun z => A z i j α β
  let L : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ (Point d)
  have hGlobal (y : Point d) : ‖iteratedFDeriv ℝ l f y‖ ≤ M := by
    obtain ⟨z, hz, a, rfl⟩ := TorusCellRepresentative.proof d y
    have hp : (fun w => f (w + lattice a)) = f := by
      funext w
      exact congrArg (fun B : Tensor d m => B i j α β) (hA.1 w a)
    rw [← iteratedFDeriv_comp_add_right, hp]
    exact hk l hl z hz i j α β
  change r ^ l * ‖iteratedFDeriv ℝ l (f ∘ L) x‖ ≤ _
  have hL : ‖L‖ ≤ ε⁻¹ := by
    calc
      ‖L‖ = ε⁻¹ * ‖ContinuousLinearMap.id ℝ (Point d)‖ := by
        simp only [L, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hε.le)]
      _ ≤ ε⁻¹ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Point d))
            (inv_nonneg.mpr hε.le)
  rw [L.iteratedFDeriv_comp_right (hA.2 i j α β) x (by simp)]
  calc
    _ ≤ r ^ l * (M * (ε⁻¹ ^ l)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (mul_le_mul (hGlobal (L x)) (pow_le_pow_left₀ (norm_nonneg _) hL l)
          (pow_nonneg (norm_nonneg _) l) hM)
    _ = (r / ε) ^ l * M := by rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ (max 1 (r / ε)) ^ k * M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact (pow_le_pow_left₀ (div_nonneg hr.le hε.le) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hl)

end BoundaryLayers
