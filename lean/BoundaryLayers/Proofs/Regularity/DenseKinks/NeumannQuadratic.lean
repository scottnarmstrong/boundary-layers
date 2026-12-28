/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannNumerator
import BoundaryLayers.Proofs.Regularity.DenseKinks.LayerLinearity
import BoundaryLayers.Proofs.Regularity.SlowBlock.Geometry
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import all BoundaryLayers.Proofs.Regularity.DenseKinks.EnergySeries

/-! The real bilinear form underlying the quadratic Neumann cone. -/

open ContinuousLinearMap
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

private def currentContract (X : PhaseSeq d (PhaseGrad d 1)) :
    Point d →L[ℝ] PhaseSeq d (PhaseVec (Fin 1)) :=
  ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (lp.mapCLM 2 (fun _ : PhaseMode d => phaseContractCLM (basis i))
      (norm_nonneg _) (fun _ => le_rfl) X)

private theorem currentContract_apply (X : PhaseSeq d (PhaseGrad d 1)) (v : Point d)
    (k : PhaseMode d) : currentContract X v k = phaseContract v (X k) := by
  classical
  apply PiLp.ext
  intro α
  simp only [currentContract, sum_apply, smulRight_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, PiLp.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, phaseContract, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ∑ l : Fin d, ((basis i l : ℝ) : ℂ) * X k (l, α) = X k (i, α) := by
    rw [Finset.sum_eq_single i]
    · simp [basis]
    · intro l _ hli
      simp [basis, hli]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  change (v i : ℂ) * (phaseContractCLM (basis i) (X k)) α =
    (v i : ℂ) * X k (i, α)
  rw [phaseContractCLM_apply]
  exact congrArg ((v i : ℂ) * ·) hi

/-- The angular numerator is the value on the diagonal of a continuous real
bilinear map. The smooth currents supply the square-summability of both inputs. -/
public theorem neumann_numerator_bilinear {k : PhaseMode d} (hk : k ≠ 0)
    {J J' : Point d → Vec (Fin d × Fin 1)} (hJ : TorusSmooth J) (hJ' : TorusSmooth J') :
    ∃ B : Point d →L[ℝ] Point d →L[ℝ] ℝ,
      ∀ v e, B v e = neumannNumerator k J J' v e := by
  obtain ⟨a, _, ha⟩ := analyticFamily_constant hJ' 0 1
  obtain ⟨b, _, hb⟩ := analyticFamily_constant hJ 0 1
  have ha₀ := ha.self_of_nhds
  have hb₀ := hb.self_of_nhds
  let e₀ : ℤ → PhaseMode d := fun c => c • k
  let w : ℤ → ℝ := fun c => ‖phaseFreq (e₀ c)‖ / phaseWeight 1 1 (e₀ c) ^ 2
  let P := modePairing (F := PhaseVec (Fin 1)) e₀ (RegSlowBlock.smul_mode_injective hk)
    w (by positivity : 0 ≤ 2 * Real.pi) (fun c => weight_bound (e₀ c))
  let U := currentContract (a 0)
  let V := currentContract (b 0)
  refine ⟨((ContinuousLinearMap.compL ℝ (Point d) (PhaseSeq d (PhaseVec (Fin 1))) ℝ).flip V).comp
    (P.comp U), ?_⟩
  intro x y
  change P (U x) (V y) = _
  rw [show P (U x) (V y) = _ from modePairing_apply e₀ _ w _ _ _ _]
  unfold neumannNumerator weightedPair
  apply tsum_congr
  intro c
  have hU : U x (e₀ c) = (phaseWeight 1 1 (e₀ c) : ℂ) • phaseContract x (phaseSlice J' (e₀ c)) := by
    rw [currentContract_apply, ha₀, ← phaseContractCLM_apply, map_smul, phaseContractCLM_apply]
    rfl
  have hV : V y (e₀ c) = (phaseWeight 1 1 (e₀ c) : ℂ) • phaseContract y (phaseSlice J (e₀ c)) := by
    rw [currentContract_apply, hb₀, ← phaseContractCLM_apply, map_smul, phaseContractCLM_apply]
    rfl
  rw [hU, hV, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hw : phaseWeight 1 1 (e₀ c) ≠ 0 := by
    simp only [phaseWeight, zpow_one, one_mul]
    positivity
  dsimp only [w, e₀] at hw ⊢
  field_simp

end BoundaryLayers.DenseKinks
