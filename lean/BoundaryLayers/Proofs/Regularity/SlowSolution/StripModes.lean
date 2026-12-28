/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.ModalDerivatives
import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! The ODE identities of the periodic phase-depth cylinder. -/

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

private theorem slow_cellSymbol {k : PhaseMode d} (hk : k ≠ 0)
    (e : Point d) (c : ℤ) (i : Fin d) :
    -(e i : ℂ) * cellSymbol (c • k) (direction k) =
      (‖phaseFreq (c • k)‖ : ℂ) * Complex.I * (slowFreq c e i : ℂ) := by
  have hp : 0 < ‖lattice k‖ := zero_lt_one.trans_le (Ball.lattice_norm_ge hk)
  have hn : inner ℝ (lattice k) (direction k) = ‖lattice k‖ := by
    rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hp.ne']
  have hi : ‖phaseFreq (c • k)‖ * slowFreq c e i =
      -(2 * Real.pi * (c : ℝ) * ‖lattice k‖) * e i :=
    congrArg (fun y : Point d => y i) (slow_freq_scaled c k e)
  have hi' : (‖phaseFreq (c • k)‖ : ℂ) * (slowFreq c e i : ℂ) =
      -(2 * (Real.pi : ℂ) * (c : ℂ) * (‖lattice k‖ : ℂ)) * (e i : ℂ) := by
    exact_mod_cast hi
  rw [cellSymbol, lattice_int_smul, real_inner_smul_left, hn]
  push_cast
  linear_combination -Complex.I * hi'

public theorem strip_mode_equations {k : PhaseMode d} (hk : k ≠ 0) (e : Point d)
    (H : Tensor d m) {v : LiftFunction d m}
    {Q : Point d × ℝ → Vec (Fin d × Fin m)}
    (hv : SmoothNear (cylinder d) v) (hvP : ∀ t ≥ 0, Periodic (fun y => v (y, t)))
    (hQ : SmoothNear (cylinder d) Q) (hQP : ∀ t ≥ 0, Periodic (fun y => Q (y, t)))
    (hflux : ∀ θ t, 0 < t → Q (θ, t) = vec fun a =>
      ∑ i, ∑ β, H a.1 i a.2 β * stripDeriv (direction k) e i v (θ, t) β)
    (hdiv : ∀ θ t, 0 < t → ∀ α : Fin m,
      ∑ i, stripDeriv (direction k) e i Q (θ, t) (i, α) = 0)
    (c : ℤ) {t : ℝ} (ht : 0 < t) :
    let U := fun s => phaseSlice (fun y => v (y, s)) (c • k)
    let P := fun s => phaseSlice (fun y => Q (y, s)) (c • k)
    let ξ := slowFreq c e
    let p := ‖phaseFreq (c • k)‖
    P t = (tensorMap H) ((p : ℂ) • (Complex.I • phaseNormal ξ (U t)) -
       phaseNormal (direction k) (deriv U t)) ∧
    phaseContract (direction k) (deriv P t) = (p : ℂ) • (Complex.I • phaseContract ξ (P t)) := by
  intro U P ξ p
  let n := direction k
  let G : Point d → Vec (Fin d × Fin m) :=
    fun θ => vec fun a => stripDeriv n e a.1 v (θ, t) a.2
  have hs (i : Fin d) :
      TorusSmooth (fun y => stripDeriv n e i v (y, t)) :=
    TailAux.sliceSmooth (TailAux.nearDirection hv _) (TailAux.directionPeriodic hv hvP _) ht.le
  have hG : TorusSmooth G := by
    refine ⟨(contDiff_piLp 2).mpr fun a => ?_, fun x z => ?_⟩
    · exact (EuclideanSpace.proj a.2 : Value m →L[ℝ] ℝ).contDiff.comp (hs a.1).1
    · ext ⟨i, α⟩
      exact congrArg (fun w : Value m => w α) ((hs i).2 x z)
  have hG' : phaseSlice G (c • k) = (p : ℂ) • (Complex.I • phaseNormal ξ (U t)) -
      phaseNormal n (deriv U t) := by
    ext ⟨i, α⟩
    change phaseSlice (fun y => stripDeriv n e i v (y, t)) (c • k) α = _
    rw [phaseSlice_stripDeriv hv hvP _ _ _ _ ht.le]
    simp only [phaseNormal, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc (-(e i : ℂ)), slow_cellSymbol hk e c i]
    ring
  constructor
  · rw [← hG', ← phaseSlice_phaseFlux H hG]
    change phaseSlice (fun θ => Q (θ, t)) (c • k) = _
    congr 1
    exact funext fun y => hflux y t ht
  · ext α
    let f (i : Fin d) (y : Point d) := stripDeriv n e i Q (y, t) (i, α)
    have hf (i : Fin d) : TorusSmooth (f i) :=
      ⟨(EuclideanSpace.proj (i, α) : Vec (Fin d × Fin m) →L[ℝ] ℝ).contDiff.comp
        (TailAux.sliceSmooth (TailAux.nearDirection hQ _)
          (TailAux.directionPeriodic hQ hQP _) ht.le).1,
        fun y z => congrArg (fun w : Vec (Fin d × Fin m) => w (i, α))
          (TailAux.directionPeriodic hQ hQP _ t ht.le y z)⟩
    have hh := coeff_real_linear (fun _ : Fin d => 1) f hf (c • k)
    have hpoint (y : Point d) : (∑ i, f i y) = 0 := hdiv y t ht α
    simp only [one_mul, Complex.ofReal_one, hpoint, Complex.ofReal_zero] at hh
    have hz : cellCoeff (fun _ : Point d => (0 : ℂ)) (c • k) = 0 := by simp [cellCoeff, average]
    rw [hz] at hh
    change 0 = ∑ i, phaseSlice (fun y => stripDeriv n e i Q (y, t)) (c • k) (i, α) at hh
    have hterm (i : Fin d) :
        phaseSlice (fun y => stripDeriv n e i Q (y, t)) (c • k) (i, α) =
          ((p : ℂ) * Complex.I) * ((ξ i : ℂ) * P t (i, α)) -
            (n i : ℂ) * deriv P t (i, α) := by
      rw [phaseSlice_stripDeriv hQ hQP n e i (c • k) ht.le, ← mul_assoc (-(e i : ℂ)),
        slow_cellSymbol hk e c i]
      change _ * P t (i, α) - (n i : ℂ) * deriv P t (i, α) = _
      rw [mul_assoc]
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
    change (∑ i, (n i : ℂ) * deriv P t (i, α)) =
      (p : ℂ) * (Complex.I * ∑ i, (ξ i : ℂ) * P t (i, α))
    rw [← mul_assoc]
    exact (sub_eq_zero.mp hh.symm).symm

end BoundaryLayers.SlowSolutionProof
