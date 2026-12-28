/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.TailAnalytic.Complexify
public import BoundaryLayers.Statements.Regularity.Analytic
public import BoundaryLayers.Statements.Regularity.Limit
import all BoundaryLayers.Proofs.Regularity.CellAnalytic.Main
import BoundaryLayers.Proofs.Regularity.BallExact.Modal
import all BoundaryLayers.Proofs.Regularity.BallLimit.Bound

/-! Complex Fourier inputs and removal of the phase weight. -/

open Filter ContinuousLinearMap
open scoped Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

variable {d m : ℕ}

public def unweight {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : ℕ) : PhaseSeq d F →L[ℂ] PhaseSeq d F :=
  CellAnalytic.diagonal (fun j => (phaseWeight 1 s j)⁻¹ • ContinuousLinearMap.id ℂ F)
    1 zero_le_one fun j => by
      rw [norm_smul, Real.norm_of_nonneg (by unfold phaseWeight; positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_id_le (𝕜 := ℂ) (E := F))
        (by unfold phaseWeight; positivity)).trans ?_
      rw [mul_one]
      apply inv_le_one_of_one_le₀
      rw [BallLimit.phaseWeight_one]
      exact one_le_pow₀ (BallLimit.wt_one_le j)

public theorem unweight_spec {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : ℕ) (x : PhaseSeq d F) (j : PhaseMode d) :
    x j = phaseWeight 1 s j • unweight s x j := by
  rw [unweight, CellAnalytic.diagonal_apply, smul_apply, id_apply, smul_smul,
    mul_inv_cancel₀, one_smul]
  unfold phaseWeight
  positivity

public theorem complex_input {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {a : ℝ} {f : ℝ → PhaseMode d → F} (h : AnalyticFamily a f) (s : ℕ) :
    ∃ X : ℂ → PhaseSeq d F, AnalyticAt ℂ X (a : ℂ) ∧
      ∀ᶠ eta : ℝ in 𝓝 a, ∀ j, X (eta : ℂ) j = phaseWeight 1 s j • f eta j := by
  obtain ⟨x, hx, hx_eq⟩ := h s
  obtain ⟨X, hX, hX_eq⟩ := complexify hx
  refine ⟨X, hX, ?_⟩
  filter_upwards [hX_eq, hx_eq] with eta h₀ h₁ j
  simpa only [h₀, Complex.coe_smul] using h₁ j

private def normalArray (b : Point d) :
    PhaseSeq d (PhaseVec (Fin m)) →L[ℂ] PhaseSeq d (PhaseGrad d m) :=
  CellAnalytic.diagonal (fun _ => normalMap b) ‖normalMap b‖ (norm_nonneg _) fun _ => le_rfl

public theorem complex_tangent_input (n : Point d) {a : ℝ}
    (w : ℝ → Fin d → Fin d → Field d m)
    (hw : ∀ i j, AnalyticFamily a fun eta => phaseSlice (w eta i j)) (s : ℕ) :
    ∃ X : ℂ → PhaseSeq d (PhaseGrad d m), AnalyticAt ℂ X (a : ℂ) ∧
      ∀ᶠ eta : ℝ in 𝓝 a, ∀ j, X (eta : ℂ) j = phaseWeight 1 s j • tangentArray n (w eta) j := by
  have h (i j : Fin d) := complex_input (hw i j) s
  choose U hUa hUe using h
  let X (z : ℂ) := ∑ i, ∑ j, normalArray (tangent n i j) (U i j z)
  refine ⟨X, ?_, ?_⟩
  · exact Finset.analyticAt_fun_sum Finset.univ fun i _ => Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      ((normalArray (tangent n i j)).analyticAt _).comp (hUa i j)
  · have hUe' : ∀ᶠ eta : ℝ in 𝓝 a, ∀ i j k, U i j (eta : ℂ) k =
        phaseWeight 1 s k • phaseSlice (w eta i j) k := by
      simpa only [Filter.eventually_all] using hUe
    filter_upwards [hUe'] with eta hη k
    simp only [X, tangentArray, lp.coeFn_sum, Finset.sum_apply, normalArray,
      CellAnalytic.diagonal_apply, hη, map_smul_of_tower, normalMap, Finset.smul_sum]
    rfl

end BoundaryLayers.TailAnalytic
