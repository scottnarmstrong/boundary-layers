/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallExact.Modes
public import BoundaryLayers.Proofs.Regularity.BallExact.Energy
import all BoundaryLayers.Proofs.Regularity.BallExact.Compare
import all BoundaryLayers.Proofs.Regularity.BallExact.Modes
import BoundaryLayers.Proofs.Regularity.RationalLimit.Spectra
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.ModalGreen
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus

/-! Comparison in the depth energy norm. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallExact

variable {d m : ℕ}
variable {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
variable (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

private theorem free_pair_zero
    (hA : SmoothCoefficients A) (hn : ‖n‖ = 1) (hv : LiftClass n v)
    (heq : LiftEquation A n v) {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (R : ℕ) (z : VB (activeModes R n) m × VB (activeModes R n) m)
    (j : modeBall d R) (hj : j.1 ∉ activeModes R n) (t : ℝ) (ht : 0 ≤ t) :
    inner ℂ ((finiteOps L R n).flux z j - phaseQ A n v t j.1)
      ((finiteOps L R n).gradient z j - phaseE n v t j.1) = 0 := by
  have hk := BallLimit.notMem_active j.2 hj
  change project n (phaseFreq j.1) = 0 at hk
  have hEq := (PhaseMovingCalculus.proof A n v hA hn hv heq j.1).2.2.1 t ht
  dsimp only at hEq
  rw [normal_frequency, show tangentialMap n j.1 (phaseU n v t j.1) = 0 by
    change Complex.I • phaseNormal (project n (phaseFreq j.1)) _ = _
    rw [hk, BallLimit.phaseNormal_zero_left, smul_zero], zero_sub] at hEq
  have hQ := (finite_normal_coord L R n hell hL hn z j).trans (extend_off _ hj)
  have hN : phaseContract n ((finiteOps L R n).flux z j - phaseQ A n v t j.1) = 0 := by
    rw [contract_sub, hQ, free_conormal hA hv heq hk t ht, sub_self]
  rw [gradient_off L R n z j hj, hEq, inner_sub_right, inner_neg_right, inner_neg_right,
    innerNormal, innerNormal, hN, inner_zero_left, inner_zero_left, neg_zero, sub_self]

public theorem compare_depth
    (hA : SmoothCoefficients A) (hn : ‖n‖ = 1) (hv : LiftClass n v)
    (heq : LiftEquation A n v) {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    {E Q : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hEL : MemLp E 2 depthMeasure) (hQL : MemLp Q 2 depthMeasure)
    (hE : ∀ t > 0, ∀ k, E t k = phaseE n v t k)
    (hQ : ∀ t > 0, ∀ k, Q t k = phaseQ A n v t k)
    (hQE : ∀ t > 0, Q t = L (E t))
    (R : ℕ) {z : ℝ → VB (activeModes R n) m × VB (activeModes R n) m}
    (hzs : ContDiff ℝ ∞ z) (hz : ∀ t, HasDerivAt z ((finiteOps L R n).generator (z t)) t)
    (hzL : MemLp z 2 depthMeasure)
    (hbc : (∀ k : activeModes R n, (z 0).1 k = phaseU n v 0 k.1) ∨
      (∀ k : activeModes R n, (z 0).2 k = phaseSlice (traceFlux A n v) k.1)) :
    let o := finiteOps L R n
    let e := fun t => o.gradient (z t) - arrayRestrict (modeBall d R) _ (E t)
    let q := fun t => o.flux (z t) - arrayRestrict (modeBall d R) _ (Q t)
    squareIntegral e ≤ (‖L‖ ^ 2 / ell ^ 2) * squareIntegral (fun t => tail R (E t)) ∧
    squareIntegral q ≤ (2 * ‖L‖ ^ 2 * (‖L‖ ^ 2 / ell ^ 2 + 1)) *
      squareIntegral (fun t => tail R (E t)) := by
  dsimp only
  let B := modeBall d R
  let S := activeModes R n
  let o := finiteOps L R n
  let V := arrayRestrict B (PhaseGrad d m)
  let T := arrayExtend B (PhaseGrad d m)
  let e : ℝ → GB B m := fun t => o.gradient (z t) - WithLp.toLp 2 (fun k : B => phaseE n v t k.1)
  let q : ℝ → GB B m := fun t => o.flux (z t) - WithLp.toLp 2 (fun k : B => phaseQ A n v t k.1)
  have heEq t (ht : 0 < t) : e t = o.gradient (z t) - V (E t) := by
    apply PiLp.ext
    intro k
    change o.gradient (z t) k - phaseE n v t k.1 = o.gradient (z t) k - V (E t) k
    rw [restrict_at, hE t ht]
  have hqEq t (ht : 0 < t) : q t = o.flux (z t) - V (Q t) := by
    apply PiLp.ext
    intro k
    change o.flux (z t) k - phaseQ A n v t k.1 = o.flux (z t) k - V (Q t) k
    rw [restrict_at, hQ t ht]
  have heL : MemLp e 2 depthMeasure := by
    apply ((o.gradient.comp_memLp' hzL).sub (V.comp_memLp' hEL)).ae_eq
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht using
      (heEq t ht).symm
  have hqL : MemLp q 2 depthMeasure := by
    apply ((o.flux.comp_memLp' hzL).sub (V.comp_memLp' hQL)).ae_eq
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht using
      (hqEq t ht).symm
  have hcomp t (ht : 0 < t) : q t = V (L (T (e t) - tail R (E t))) := by
    rw [hqEq t ht, heEq t ht, hQE t ht]
    change V (L (T (o.gradient (z t)))) - V (L (E t)) = _
    rw [← map_sub, ← map_sub]
    congr 2
    change _ = T (o.gradient (z t) - V (E t)) - (E t - T (V (E t)))
    rw [map_sub]
    abel
  let j (k : S) : B := ⟨k.1, active_subset R n k.2⟩
  let w (k : S) := fun t => (z t).1 k - phaseU n v t k.1
  have hmodal (k : S) :
      SmoothNear (Ici 0) (w k) ∧ MemLp (w k) 2 depthMeasure ∧
      SmoothNear (Ici 0) (fun t => q t (j k)) ∧
      (∀ t ≥ 0, e t (j k) = Complex.I • phaseNormal (phaseFreq k.1) (w k t) -
        phaseNormal n (deriv (w k) t)) ∧
      (∀ t > 0, phaseContract n (deriv (fun s => q s (j k)) t) =
        Complex.I • phaseContract (phaseFreq k.1) (q t (j k))) ∧
      phaseContract n (q 0 (j k)) = (z 0).2 k - phaseSlice (traceFlux A n v) k.1 := by
    obtain ⟨hu, hQsm, hEq, hDiv, hbot, _⟩ :=
      PhaseMovingCalculus.proof A n v hA hn hv heq k.1
    dsimp only at hEq hDiv hbot
    let p : VB S m →L[ℂ] PhaseVec (Fin m) := PiLp.proj 2 _ k
    let uR := fun t => (z t).1 k
    let qR := fun t => o.flux (z t) (j k)
    have hsU : SmoothNear (Ici 0) uR :=
      finite_proj_smooth (p.comp (ContinuousLinearMap.fst ℂ (VB S m) (VB S m))) hzs
    have hsQ : SmoothNear (Ici 0) qR :=
      finite_proj_smooth ((PiLp.proj 2 _ (j k)).comp o.flux) hzs
    have hw := smoothNear_sub hsU hu
    have hq := smoothNear_sub hsQ hQsm
    have hdE t (ht : 0 ≤ t) : e t (j k) = Complex.I • phaseNormal (phaseFreq k.1) (w k t) -
        phaseNormal n (deriv (w k) t) := by
      change o.gradient (z t) (j k) - phaseE n v t k.1 = _
      rw [finite_gradient_coord L R n hz k t, hEq t ht]
      have hd := ((nearDeriv hsU ht).sub (nearDeriv hu ht)).deriv
      change deriv (w k) t = _ at hd
      rw [hd]
      change (Complex.I • normalMap (phaseFreq k.1) (uR t) - normalMap n (deriv uR t)) -
        (Complex.I • normalMap (phaseFreq k.1) (phaseU n v t k.1) -
          normalMap n (deriv (fun s => phaseU n v s k.1) t)) =
        Complex.I • normalMap (phaseFreq k.1) (uR t - phaseU n v t k.1) -
        normalMap n (deriv uR t - deriv (fun s => phaseU n v s k.1) t)
      rw [map_sub, map_sub, smul_sub]
      abel
    have hdQ t (ht : 0 < t) : phaseContract n (deriv (fun s => q s (j k)) t) =
        Complex.I • phaseContract (phaseFreq k.1) (q t (j k)) := by
      have hd := ((nearDeriv hsQ ht.le).sub (nearDeriv hQsm ht.le)).deriv
      change deriv (fun s => q s (j k)) t = _ at hd
      rw [hd]
      rw [contract_sub]
      change phaseContract n (deriv qR t) -
          phaseContract n (deriv (fun s => phaseQ A n v s k.1) t) =
        Complex.I • phaseContract (phaseFreq k.1) (qR t - phaseQ A n v t k.1)
      rw [finite_divergence_coord L R n hell hL hn hz k t, ← hDiv t ht, ← smul_sub]
      rw [contract_sub]
    have hb : phaseContract n (q 0 (j k)) = (z 0).2 k - phaseSlice (traceFlux A n v) k.1 := by
      change phaseContract n (qR 0 - phaseQ A n v 0 k.1) = _
      rw [contract_sub, hbot, finite_normal_coord L R n hell hL hn, extend_at (z 0).2 k]
    have hk := (BallLimit.mem_active.mp k.2).2
    have ht := gradient_trace n (phaseFreq k.1) hn (w k) hw _ (modal_mem heL (j k)) hdE
    exact ⟨hw, ht.1 (norm_pos_iff.mpr hk), hq, hdE, hdQ, hb⟩
  have hp : (∫ t, inner ℂ (q t) (e t) ∂depthMeasure) = 0 := by
    classical
    rw [finite_pair_integral hqL heL]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.1 ∈ S
    · let k : S := ⟨i.1, hi⟩
      obtain ⟨hw, hwL, hq, hEq, hDiv, hbot⟩ := hmodal k
      change (∫ t, inner ℂ (q t (j k)) (e t (j k)) ∂depthMeasure) = 0
      rw [modal_pair n (phaseFreq k.1) hq hw (modal_mem hqL (j k)) hwL hDiv
        (modal_mem heL (j k)) (fun t ht => hEq t ht.le), hbot]
      rcases hbc with h | h
      · change inner ℂ _ ((z 0).1 k - phaseU n v 0 k.1) = 0
        rw [h k, sub_self, inner_zero_right]
      · rw [h k, sub_self, inner_zero_left]
    · have hzero : (fun t => inner ℂ (q t i) (e t i)) =ᵐ[depthMeasure] fun _ => 0 := by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
        exact free_pair_zero L hA hn hv heq hell hL R (z t) i hi t ht.le
      rw [integral_congr_ae hzero, integral_zero]
  obtain ⟨hEbound, hQbound⟩ := compare_energy L hell hL R hEL heL hqL hcomp hp
  have haeE : e =ᵐ[depthMeasure] fun t => o.gradient (z t) - V (E t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht using
      heEq t ht
  have haeQ : q =ᵐ[depthMeasure] fun t => o.flux (z t) - V (Q t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht using
      hqEq t ht
  have heSq : squareIntegral e = squareIntegral (fun t => o.gradient (z t) - V (E t)) :=
    integral_congr_ae (haeE.mono fun _ h => congrArg (fun x => ‖x‖ ^ 2) h)
  have hqSq : squareIntegral q = squareIntegral (fun t => o.flux (z t) - V (Q t)) :=
    integral_congr_ae (haeQ.mono fun _ h => congrArg (fun x => ‖x‖ ^ 2) h)
  exact ⟨heSq ▸ hEbound, hqSq ▸ hQbound⟩

end BoundaryLayers.RationalLimit
