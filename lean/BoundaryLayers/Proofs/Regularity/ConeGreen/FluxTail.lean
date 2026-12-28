/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.DirichletFlux
import BoundaryLayers.Proofs.Regularity.ConeGreen.DepthLimit
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts

/-! Uniform exponential depth bounds for the finite Dirichlet flux. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit BallLimit

variable {d m : ℕ}

public theorem dirichlet_flux_mode_tail {A : Coeff d m} {ell : ℝ}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {f : Field d m} (hf : TorusSmooth f)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j)
    (hMem : ∀ R j, MemLp (fun t => ballDirichletGradient L R (direction k) x t j)
      2 (volume.restrict (Ioi (0 : ℝ))))
    (hMemQ : ∀ R j, MemLp (fun t => ballDirichletFlux L R (direction k) x t j)
      2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ R j s, 0 ≤ s →
      (∫ t in Ioi s, ‖ballDirichletFlux L R (direction k) x t j‖ ^ 2) ≤ C * Real.exp (-(κ * s)) := by
  obtain ⟨N, hN, _⟩ := PhaseWeightFacts.proof d
  have hsumm : Summable (fun j : PhaseMode d => (wt j ^ N)⁻¹) := by
    simpa [phaseWeight, zpow_neg, zpow_natCast] using hN
  obtain ⟨C, κ, hC, hκ, hB⟩ := dirichlet_mode_energy L hA he hL hk f hf x hx N
  let S : ℝ := ∑' j : PhaseMode d, (wt j ^ N)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun j => by unfold wt; positivity
  refine ⟨‖L‖ ^ 2 * (C * S), κ, by positivity, hκ, ?_⟩
  intro R j s hs
  let n := direction k
  let T := modeBall d R
  let E := fun t => (ballOps L R (activeModes R n) n).gradient (ballState L R n x t)
  have hq (t : ℝ) : ‖ballDirichletFlux L R n x t j‖ ≤ ‖L‖ * ‖E t‖ := by
    by_cases hj : j ∈ T
    · unfold ballDirichletFlux
      rw [extend_of_mem _ _ hj]
      exact (PiLp.norm_apply_le _ _).trans (coeffB_norm le_rfl T (E t))
    · unfold ballDirichletFlux
      rw [extend_of_notMem _ _ hj, norm_zero]
      positivity
  have hcoord (i : T) (t : ℝ) : ballDirichletGradient L R n x t i = E t i :=
    extend_of_mem T (E t) i.2
  have hi (i : T) : IntegrableOn (fun t => ‖E t i‖ ^ 2) (Ioi s) := by
    have h : IntegrableOn (fun t => ‖ballDirichletGradient L R n x t i‖ ^ 2) (Ioi 0) :=
      (hMem R i).integrable_norm_pow (p := 2) (by decide)
    have h := h.mono_set (Ioi_subset_Ioi hs)
    exact h.congr (Eventually.of_forall fun t => congrArg (fun y => ‖y‖ ^ 2) (hcoord i t))
  have hEin : IntegrableOn (fun t => ‖E t‖ ^ 2) (Ioi s) := by
    change Integrable _ (volume.restrict (Ioi s))
    simp only [PiLp.norm_sq_eq_of_L2 (fun _ : T => PhaseGrad d m) (E _)]
    exact integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hsum : (∫ t in Ioi s, ‖E t‖ ^ 2) ≤ C * S * Real.exp (-(κ * s)) := by
    simp only [PiLp.norm_sq_eq_of_L2 (fun _ : T => PhaseGrad d m) (E _)]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    calc
      _ ≤ ∑ i : T, (C * Real.exp (-(κ * s))) * (wt i.1 ^ N)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        have heq := integral_congr_ae (μ := volume.restrict (Ioi s))
          (Eventually.of_forall fun t => congrArg (fun y => ‖y‖ ^ 2) (hcoord i t))
        have h := heq.symm.le.trans (hB R i.1 s hs)
        have hwt : (1 : ℝ) ≤ wt i.1 ^ N := one_le_pow₀ (wt_one_le _)
        have hinv : (wt i.1 ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hwt
        have hu : (wt i.1 ^ N)⁻¹ ^ 2 ≤ (wt i.1 ^ N)⁻¹ := by
          rw [pow_two]
          exact mul_le_of_le_one_right (by unfold wt; positivity) hinv
        calc
          _ ≤ C * ((wt i.1 ^ N)⁻¹ ^ 2) * Real.exp (-(κ * s)) := h
          _ ≤ C * (wt i.1 ^ N)⁻¹ * Real.exp (-(κ * s)) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.attach_eq_univ (s := T), Finset.sum_attach T (fun j => (wt j ^ N)⁻¹)]
        have hle := hsumm.sum_le_tsum T (fun j _ => by unfold wt; positivity)
        calc
          _ ≤ (C * Real.exp (-(κ * s))) * S := by gcongr
          _ = _ := by ring
  have hiQ : IntegrableOn (fun t => ‖ballDirichletFlux L R n x t j‖ ^ 2) (Ioi s) := by
    have hi₀ : IntegrableOn (fun t => ‖ballDirichletFlux L R n x t j‖ ^ 2) (Ioi 0) :=
      (hMemQ R j).integrable_norm_pow (p := 2) (by decide)
    exact hi₀.mono_set (Ioi_subset_Ioi hs)
  calc
    _ ≤ ∫ t in Ioi s, ‖L‖ ^ 2 * ‖E t‖ ^ 2 := integral_mono hiQ (hEin.const_mul _) fun t => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hq t) 2
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by ring)

end BoundaryLayers.ConeGreen
