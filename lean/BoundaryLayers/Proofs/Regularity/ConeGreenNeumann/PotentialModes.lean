/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.PoleState
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.PotentialDecay
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.SquareDecay
import BoundaryLayers.Proofs.Regularity.BallSlope.Decay
import BoundaryLayers.Proofs.Regularity.RationalLimit.PhaseRemoval
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay

/-! Modewise comparison of the potential part of the fixed-phase depth derivative. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball BallSlope RationalLimit

variable {D m : ℕ}
variable {k : PhaseMode (D + 1)}
variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}

local notation "ν" => direction k
local notation "μ" => volume.restrict (Ioi (0 : ℝ))
local notation "coef" => (fun j => Complex.I * (phaseA ν j : ℂ))

@[expose] public def finitePotentialTerm (F : ∀ R, FastFamily (D + 1) m R)
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (k : PhaseMode (D + 1)) (R : ℕ) (j : PhaseMode (D + 1)) (t : ℝ) : PhaseVec (Fin m) :=
  (Complex.I * (phaseA (direction k) j : ℂ)) •
    arrayExtend (nonzeroModes (D + 1) R) _ ((F R).state L (direction k) t).1 j

private theorem finitePotentialTerm_continuous (F : ∀ R, FastFamily (D + 1) m R)
    (R : ℕ) (j : PhaseMode (D + 1)) : Continuous (finitePotentialTerm F L k R j) := by
  have hZ : Continuous ((F R).state L ν) := continuous_iff_continuousAt.mpr fun t =>
    (evolve_deriv (ballOps L R (nonzeroModes (D + 1) R) (unitNormal ν)).generator
      ((F R).value ν, (F R).flux ν) t).continuousAt
  let ev := lp.evalCLM ℂ (fun _ : PhaseMode (D + 1) => PhaseVec (Fin m)) 2 j
  exact (ev.continuous.comp ((arrayExtend (nonzeroModes (D + 1) R) _).continuous.comp
    (continuous_fst.comp hZ))).const_smul (coef j)

private theorem norm_finitePotentialTerm {F : ∀ R, FastFamily (D + 1) m R}
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    {ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L) (hk : k ≠ 0)
    (R : ℕ) (j : PhaseMode (D + 1)) (t : ℝ) (hj : j ∈ nonzeroModes (D + 1) R) :
    ‖finitePotentialTerm F L k R j t‖ = ‖coef j‖ * ‖finitePolePotential L R ν x j t‖ := by
  rw [finitePotentialTerm, norm_smul, Ball.extend_apply, dite_eq_left hj]
  have hp := (hF R).pole_potential hk hε hacc ⟨j, hj⟩ t
  have hnorm := congrArg norm hp
  rw [norm_smul, norm_phaseRotation, one_mul] at hnorm
  rw [hnorm]

public theorem finitePotentialTerm_tendsto {A : Coeff (D + 1) m}
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hk : k ≠ 0) {g : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction (D + 1) m} (hv : NeumannLift A ν (liftTangentDatum ν g) v)
    (hx : ∀ j, x j = tangentArray ν g j)
    {F : ∀ R, FastFamily (D + 1) m R} (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    (j : PhaseMode (D + 1)) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun R => finitePotentialTerm F L k R j t) atTop (𝓝 (coef j • phaseU ν v t j)) := by
  by_cases hj : j = 0
  · have ha : phaseA ν j = 0 := by simp [hj, phaseA, Ball.phaseFreq_zero]
    simp only [finitePotentialTerm, ha, Complex.ofReal_zero, mul_zero, zero_smul]
    exact tendsto_const_nhds
  obtain ⟨e, he, hE⟩ := finitePolePotential_limit L hε hacc hA he hL hk hg hv x hx hj
  have hphase : phaseRotation ν j t • phaseU ν v t j = phaseSlice (fun θ => v (θ,t)) j :=
    phase_removal (RationalLayer.slice_smooth hv.1.1 hv.1.2.1 ht) ν j
  have hp : Tendsto (fun R => arrayExtend (nonzeroModes (D + 1) R) _
      ((F R).state L ν t).1 j) atTop (𝓝 (phaseU ν v t j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [BallExact.eventually_ball j] with R hR
    have hjR : j ∈ nonzeroModes (D + 1) R := mem_nonzeroModes.mpr ⟨hj, (mem_modeBall_norm hR)⟩
    rw [Ball.extend_apply, dite_eq_left hjR]
    have h := hE R t ht
    rw [← (hF R).pole_potential hk hε hacc ⟨j, hjR⟩ t, ← hphase, ← smul_sub,
      norm_smul, norm_phaseRotation, one_mul] at h
    exact h
  exact hp.const_smul (coef j)

public theorem potential_mode_square_data {A : Coeff (D + 1) m}
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    (hk : k ≠ 0) {g : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction (D + 1) m} (hv : NeumannLift A ν (liftTangentDatum ν g) v)
    (hx : ∀ j, x j = tangentArray ν g j)
    {F : ∀ R, FastFamily (D + 1) m R} (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x) :
    let u := fun j t => coef j • phaseU ν v t j
    let uR := fun R j t => finitePotentialTerm F L k R j t
    ∃ C ≥ 0, ∀ j, MemLp (u j) 2 μ ∧
      (∀ R, MemLp (uR R j) 2 μ) ∧
      Real.sqrt (squareNorm (u j)) ≤ C * ‖coef j‖ ∧
      (∀ R, Real.sqrt (squareNorm (uR R j)) ≤ C * ‖coef j‖) ∧
      Tendsto (fun R => squareNorm (uR R j - u j)) atTop (𝓝 0) := by
  intro u uR
  obtain ⟨C, c, hC, hc, hb⟩ := finitePolePotential_decay L hε hacc hA he hL hk hg x hx
  let K := Real.sqrt (∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) ^ 2)
  refine ⟨C * K, mul_nonneg hC (Real.sqrt_nonneg _), fun j => ?_⟩
  let Cj := C * ‖coef j‖
  have hCj : 0 ≤ Cj := mul_nonneg hC (norm_nonneg _)
  have hbR (R : ℕ) (t : ℝ) (ht : 0 ≤ t) : ‖uR R j t‖ ≤ Cj * Real.exp (-(c * t)) := by
    by_cases hj : j ∈ nonzeroModes (D + 1) R
    · rw [show ‖uR R j t‖ = _ from norm_finitePotentialTerm hF hε hacc hk R j t hj]
      exact (mul_le_mul_of_nonneg_left (hb R j t ht) (norm_nonneg _)).trans_eq (by
        dsimp [Cj]
        ring)
    · simp only [uR, finitePotentialTerm, Ball.extend_apply, dite_eq_right hj, smul_zero, norm_zero]
      exact mul_nonneg hCj (Real.exp_pos _).le
  have hp (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun R => uR R j t) atTop (𝓝 (u j t)) :=
    finitePotentialTerm_tendsto hε hacc hA he hL hk hg hv hx hF j t ht
  have hbu (t : ℝ) (ht : 0 ≤ t) : ‖u j t‖ ≤ Cj * Real.exp (-(c * t)) :=
    le_of_tendsto (hp t ht).norm (Eventually.of_forall fun R => hbR R t ht)
  have hUR (R : ℕ) : AEStronglyMeasurable (uR R j) μ :=
    (finitePotentialTerm_continuous F R j).aestronglyMeasurable
  obtain ⟨⟨s, hs, hsI, hUs⟩, _, _, _⟩ :=
    PhaseMovingCalculus.proof A ν v hA (direction_norm hk) hv.1 hv.2.1 j
  have hU : AEStronglyMeasurable (u j) μ := by
    have hc' : ContinuousOn (u j) (Ioi (0 : ℝ)) :=
      (hUs.continuousOn.mono (Ioi_subset_Ici_self.trans hsI)).const_smul (coef j)
    exact hc'.aestronglyMeasurable measurableSet_Ioi
  have hU2 := exp_square_bound hCj hc hU hbu
  have hUR2 (R : ℕ) := exp_square_bound hCj hc (hUR R) (hbR R)
  refine ⟨hU2.1, fun R => (hUR2 R).1, ?_, fun R => ?_, tendsto_squareNorm_of_exp hc hU hUR hbu hbR hp⟩
  · exact hU2.2.trans_eq (by dsimp [Cj, K]; ring)
  · exact (hUR2 R).2.trans_eq (by dsimp [Cj, K]; ring)

end BoundaryLayers.ConeGreenNeumann
