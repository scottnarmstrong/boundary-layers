/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import all BoundaryLayers.Proofs.Phase.WeightedPhasePairings.SlicePair
import all BoundaryLayers.Proofs.Expansion.Decay.FreePart
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Regularity.RationalLayer.Average

/-! Fourier coefficients of the fixed-phase depth derivative of a layer. -/

open ContinuousLinearMap Filter MeasureTheory
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {d m : ℕ}

/-- The depth derivative entering the Green integral is the derivative of the moving potential. -/
public theorem phase_fixedDepth {n : Point d} {v : LiftFunction d m} (hv : LiftClass n v)
    (j : PhaseMode d) {t : ℝ} (ht : 0 ≤ t) :
    phaseMoving n (fun z => fderiv ℝ v z (n, 1)) t j =
      deriv (fun s => phaseU n v s j) t := by
  refine PiLp.ext fun a => ?_
  have h := (movingScalarDeriv n (componentNear hv.1 a) j ht).deriv
  have hpot : movingScalar n (component a ∘ v) j = (fun s => phaseU n v s j a) := rfl
  rw [hpot, derivComponent (uSmooth n hv j) ht a] at h
  rw [h]
  change (∫ y, cellCharacter (-j) y * ((fderiv ℝ v (y + t • n, t) (n, 1) a : ℝ) : ℂ) ∂torus d) =
    ∫ y, cellCharacter (-j) y * fderiv ℝ (component a ∘ v) (y + t • n, t) (n, 1) ∂torus d
  apply integral_congr_ae
  filter_upwards with y
  have hd := (RationalLayer.smoothAt hv.1 (z := (y + t • n, t)) ht).differentiableAt (by simp)
  rw [fderiv_comp _ (component a).differentiableAt hd, ContinuousLinearMap.fderiv, comp_apply]
  rfl

/-- The fixed-phase depth derivative is recovered modewise from the potential and the
normal component of the lifted gradient. -/
public theorem phase_fixedDepth_eq {n : Point d} {v : LiftFunction d m} (hn : ‖n‖ = 1)
    (hv : LiftClass n v) (j : PhaseMode d) {t : ℝ} (ht : 0 ≤ t) :
    phaseMoving n (fun z => fderiv ℝ v z (n, 1)) t j =
      (Complex.I * (phaseA n j : ℂ)) • phaseU n v t j - phaseContractCLM n (phaseE n v t j) := by
  rw [phase_fixedDepth hv j ht, movingGradient n hv j ht, map_sub, map_smul,
    phaseContractCLM_apply, phaseContractCLM_apply, BallExact.contract_normal,
    BallExact.contract_normal, real_inner_self_eq_norm_sq, hn]
  simp only [phaseA, one_pow, Complex.ofReal_one, one_smul, smul_smul, sub_sub_cancel]

/-- Moving both factors by the same phase leaves their periodic pairing unchanged. -/
public theorem moving_parseval_pair {ι : Type} [Fintype ι] {u q : Point d × ℝ → Vec ι}
    (n : Point d) (t : ℝ) (hu : TorusSmooth (fun θ => u (θ, t)))
    (hq : TorusSmooth (fun θ => q (θ, t))) :
    HasSum (fun j => (inner ℂ (phaseMoving n u t j) (phaseMoving n q t j)).re)
      (average fun θ => inner ℝ (u (θ, t)) (q (θ, t))) := by
  let f : Point d → Vec ι := fun θ => u (θ + t • n, t)
  let g : Point d → Vec ι := fun θ => q (θ + t • n, t)
  have smooth_shift {s : Point d → Vec ι} (hs : TorusSmooth s) :
      TorusSmooth (fun θ => s (θ + t • n)) := by
    refine ⟨hs.1.comp (contDiff_id.add contDiff_const), fun θ j => ?_⟩
    change s (θ + lattice j + t • n) = s (θ + t • n)
    rw [add_right_comm θ (lattice j), hs.2]
  have h := block_parseval_pair f g (smooth_shift hu) (smooth_shift hq)
  have hmean := Decay.average_add
    (hu.1.continuous.inner (𝕜 := ℝ) hq.1.continuous)
    (fun θ j => congrArg₂ (inner ℝ) (hu.2 θ j) (hq.2 θ j)) (t • n)
  change HasSum _ (average (fun θ => inner ℝ (f θ) (g θ))) at h
  dsimp only [f, g] at h
  rw [hmean] at h
  exact h

/-- Spatial contraction commutes with the moving Fourier transform of a flux slice. -/
public theorem phase_flux_contract {A : Coeff d m} {n w : Point d} {v : LiftFunction d m}
    (hA : SmoothCoefficients A) (hv : LiftClass n v) (j : PhaseMode d) {t : ℝ} (ht : 0 < t) :
    phaseMoving n (fun z => ∑ i, w i • liftFlux A n v i z) t j =
      phaseContract w (phaseQ A n v t j) := by
  refine PiLp.ext fun α => ?_
  have hqS (i : Fin d) : TorusSmooth (fun θ => liftFlux A n v i (θ + t • n, t)) := by
    have hs := (RationalLayer.slice_smooth (TailAux.fluxNear hA hv i)
        (TailAux.fluxPeriodic hA hv i) ht.le).1
    refine ⟨hs.comp (contDiff_id.add contDiff_const), fun θ k => ?_⟩
    change liftFlux A n v i (θ + lattice k + t • n, t) = liftFlux A n v i (θ + t • n, t)
    rw [add_right_comm θ (lattice k)]
    exact TailAux.fluxPeriodic hA hv i t ht.le (θ + t • n) k
  let q (i : Fin d) (θ : Point d) : ℂ :=
    cellCharacter (-j) θ * (liftFlux A n v i (θ + t • n, t) α : ℂ)
  have hi (i : Fin d) : Integrable (q i) (torus d) := by
    have hcont := Complex.continuous_ofReal.comp ((EuclideanSpace.proj α).continuous.comp (hqS i).1.continuous)
    refine RationalLayer.torus_integrable ((Decay.continuous_character (-j)).mul hcont) ?_
    intro θ k
    simp only [q, Decay.periodic_character (-j) θ k]
    have h := congrArg (fun a : Value m => a α) ((hqS i).2 θ k)
    rw [h]
  change (∫ θ, cellCharacter (-j) θ *
      ((∑ i, w i • liftFlux A n v i (θ + t • n, t)) α : ℂ) ∂torus d) =
    ∑ i, (w i : ℂ) * ∫ θ, q i θ ∂torus d
  have heq (θ : Point d) :
      cellCharacter (-j) θ * ((∑ i, w i • liftFlux A n v i (θ + t • n, t)) α : ℂ) =
        ∑ i, (w i : ℂ) * q i θ := by
    change cellCharacter (-j) θ *
      ((EuclideanSpace.proj (𝕜 := ℝ) α (∑ i, w i • liftFlux A n v i (θ + t • n, t)) : ℝ) : ℂ) = _
    simp only [q, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show EuclideanSpace.proj (𝕜 := ℝ) α (liftFlux A n v i (θ + t • n, t)) =
      liftFlux A n v i (θ + t • n, t) α from rfl]
    ring
  simp only [heq]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp only [integral_const_mul]

end BoundaryLayers.ConeGreen
