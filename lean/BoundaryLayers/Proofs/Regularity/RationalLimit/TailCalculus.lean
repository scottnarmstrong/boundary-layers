/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.RationalLimit.PhaseRemoval
import all BoundaryLayers.Proofs.Phase.PotentialAndFullSignedLayerEstimate.BoundedPotential
import BoundaryLayers.Proofs.Regularity.BallExact.Modal
public import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Normal integration for the exact lifted Dirichlet potential. -/

open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

@[expose] public section

/-- The inverse translation of the moving gradient coefficients. -/
def phaseRotation (n : Point d) (k : PhaseMode d) (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((phaseA n k * t : ℝ) : ℂ)))

end

public theorem norm_phaseRotation (n : Point d) (k : PhaseMode d) (t : ℝ) :
    ‖phaseRotation n k t‖ = 1 := by
  simp [phaseRotation, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

public theorem continuous_phaseRotation (n : Point d) (k : PhaseMode d) :
    Continuous (phaseRotation n k) := by unfold phaseRotation; fun_prop

public theorem exact_mode_integral {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    {f : Field d m} (hv : DirichletLift A n f v) (hn : ‖n‖ = 1) (k : PhaseMode d)
    (hi : IntegrableOn (fun t => phaseRotation n k t • phaseE n v t k) (Ioi 0)) :
    let p := fun t => phaseSlice (fun θ => v (θ,t)) k
    let q := fun t => -phaseContractCLM n (phaseRotation n k t • phaseE n v t k)
    (∀ t ≥ 0, p t = phaseSlice f k + ∫ s in 0..t, q s) ∧
      Tendsto p atTop (𝓝 (phaseSlice f k + ∫ s in Ioi 0, q s)) := by
  intro p q
  have hqi : IntegrableOn q (Ioi 0) :=
    ((phaseContractCLM n).restrictScalars ℝ |>.integrable_comp hi).neg
  have hEq (t : ℝ) (ht : 0 ≤ t) : p t = rotate n k t • phaseU n v t k := by
    have hsm := TailAux.sliceSmooth hv.1.1 hv.1.2.1 ht
    have hphase := phase_removal hsm n k
    change phaseSlice (fun θ => v (θ,t)) k = _
    rw [← hphase]
    congr 1
    unfold rotate
    rw [Complex.ofReal_mul, ← mul_assoc, neg_mul]
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => rotate n k s • phaseU n v s k) (q t) t := by
    have h := rotated_mode_deriv PhaseMovingCalculus.proof n hn v hv.1 k 0 t ht
    simp only [phaseWeight, zpow_zero, one_smul, neg_one_smul] at h
    refine h.congr_deriv ?_
    rw [show q t = -phaseContractCLM n (phaseRotation n k t • phaseE n v t k) from rfl, map_smul,
      phaseContractCLM_apply, smul_neg]
    congr 1
    unfold rotate phaseRotation
    rw [Complex.ofReal_mul, ← mul_assoc, neg_mul]
  have hEqI (t : ℝ) (ht : 0 ≤ t) : p t = phaseSlice f k + ∫ s in 0..t, q s := by
    have hInt : IntervalIntegrable q volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (hqi.mono_set Ioc_subset_Ioi_self)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (by rw [uIcc_of_le ht] at hs; exact hs.1)) hInt
    rw [← hEq t ht, ← hEq 0 le_rfl] at hFTC
    have hp0 : p 0 = phaseSlice f k := by
      change phaseSlice (fun θ => v (θ,0)) k = _
      rw [show (fun θ => v (θ,0)) = f from funext hv.2.2]
    rw [hFTC, hp0]
    abel
  refine ⟨hEqI, ?_⟩
  refine ((intervalIntegral_tendsto_integral_Ioi 0 hqi tendsto_id).const_add (phaseSlice f k)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hEqI t ht).symm

end BoundaryLayers.RationalLimit
