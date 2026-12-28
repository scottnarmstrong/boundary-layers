/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallExact.Modes
public import BoundaryLayers.Proofs.Regularity.BallExact.Energy
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.ModalGreen
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus

/-! Comparison with the exact layer. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BoundaryLayers.BallExact

variable {d m : ℕ}
variable {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
variable (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

private theorem modal_mem {B : Finset (PhaseMode d)} {f : ℝ → GB B m}
    (hf : MemLp f 2 depthMeasure) (k : B) : MemLp (fun t => f t k) 2 depthMeasure :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : B => PhaseGrad d m) k).comp_memLp' hf

private theorem modal_square_le {B : Finset (PhaseMode d)} {f : ℝ → GB B m}
    (hf : MemLp f 2 depthMeasure) (k : B) :
    squareIntegral (fun t => f t k) ≤ squareIntegral f :=
  integral_mono ((modal_mem hf k).integrable_norm_pow (p := 2) (by decide))
    (hf.integrable_norm_pow (p := 2) (by decide))
    (fun t => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (f t) k) 2)

private theorem finite_proj_smooth {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : V →L[ℂ] F)
    {z : ℝ → V} (hz : ContDiff ℝ ∞ z) : SmoothNear (Ici 0) (fun t => P (z t)) :=
  ⟨univ, isOpen_univ, subset_univ _, ((P.restrictScalars ℝ).contDiff.comp hz).contDiffOn⟩

private theorem contract_sub (a : Point d) (x y : PhaseGrad d m) :
    phaseContract a (x - y) = phaseContract a x - phaseContract a y := by
  rw [← phaseContractCLM_apply, map_sub, phaseContractCLM_apply, phaseContractCLM_apply]

private theorem mean_pair_zero
    (hA : SmoothCoefficients A) (hn : Diophantine n) (hv : LiftClass n v)
    (heq : LiftEquation A n v) {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (R : ℕ) (z : VB (activeModes R n) m × VB (activeModes R n) m)
    (j : modeBall d R) (hj : j.1 ∉ activeModes R n) (t : ℝ) (ht : 0 ≤ t) :
    inner ℂ ((finiteOps L R n).flux z j - phaseQ A n v t j.1)
      ((finiteOps L R n).gradient z j - phaseE n v t j.1) = 0 := by
  have hk : j.1 = 0 := by
    by_contra hh
    exact hj ((active_iff hn R j.1).mpr ⟨j.2, hh⟩)
  have hEq := (PhaseMovingCalculus.proof A n v hA hn.1 hv heq j.1).2.2.1 t ht
  dsimp only at hEq
  have hQ := (finite_normal_coord L R n hell hL hn.1 z j).trans (extend_off _ hj)
  have hQ₀ : phaseContract n (phaseQ A n v t j.1) = 0 := by
    rw [hk]
    exact phaseContract_zeroMode hA n hv heq t ht
  have hz : phaseNormal (phaseFreq j.1) (phaseU n v t j.1) = 0 := by
    rw [hk, phaseFreq_zero]
    apply PiLp.ext
    intro a
    simp [phaseNormal]
  have hN : phaseContract n ((finiteOps L R n).flux z j - phaseQ A n v t j.1) = 0 := by
    rw [contract_sub, hQ, hQ₀, sub_self]
  rw [gradient_off L R n z j hj, hEq, hz, smul_zero, zero_sub, inner_sub_right,
    inner_neg_right, inner_neg_right, innerNormal, innerNormal, hN, inner_zero_left,
    inner_zero_left, neg_zero, sub_self]

public theorem compare_layer
    (hA : SmoothCoefficients A) (hn : Diophantine n) (hv : LiftClass n v)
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
    ∀ k : activeModes R n,
      phaseP n k.1 * ‖(z 0).1 k - phaseU n v 0 k.1‖ ^ 2 ≤
        (‖L‖ ^ 2 / ell ^ 2) * squareIntegral (fun t => tail R (E t)) ∧
      ‖(z 0).2 k - phaseSlice (traceFlux A n v) k.1‖ ^ 2 ≤
        phaseP n k.1 * (2 * ‖L‖ ^ 2 * (‖L‖ ^ 2 / ell ^ 2 + 1)) *
          squareIntegral (fun t => tail R (E t)) := by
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
      phaseContract n (q 0 (j k)) = (z 0).2 k - phaseSlice (traceFlux A n v) k.1 ∧
      phaseP n k.1 * ‖w k 0‖ ^ 2 ≤ squareIntegral (fun t => e t (j k)) := by
    obtain ⟨hu, hQsm, hEq, hDiv, hbot, _⟩ :=
      PhaseMovingCalculus.proof A n v hA hn.1 hv heq k.1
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
      rw [finite_divergence_coord L R n hell hL hn.1 hz k t, ← hDiv t ht, ← smul_sub]
      rw [contract_sub]
    have hb : phaseContract n (q 0 (j k)) = (z 0).2 k - phaseSlice (traceFlux A n v) k.1 := by
      change phaseContract n (qR 0 - phaseQ A n v 0 k.1) = _
      rw [contract_sub, hbot, finite_normal_coord L R n hell hL hn.1, extend_at (z 0).2 k]
    have hk := (active_iff hn R k.1).mp k.2
    have ht := gradient_trace n (phaseFreq k.1) hn.1 (w k) hw _ (modal_mem heL (j k)) hdE
    exact ⟨hw, ht.1 (positive_phaseP hn hk.2), hq, hdE, hdQ, hb, ht.2⟩
  have hp : (∫ t, inner ℂ (q t) (e t) ∂depthMeasure) = 0 := by
    classical
    rw [finite_pair_integral hqL heL]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.1 ∈ S
    · let k : S := ⟨i.1, hi⟩
      obtain ⟨hw, hwL, hq, hEq, hDiv, hbot, _⟩ := hmodal k
      change (∫ t, inner ℂ (q t (j k)) (e t (j k)) ∂depthMeasure) = 0
      rw [modal_pair n (phaseFreq k.1) hq hw (modal_mem hqL (j k)) hwL hDiv
        (modal_mem heL (j k)) (fun t ht => hEq t ht.le), hbot]
      rcases hbc with h | h
      · change inner ℂ _ ((z 0).1 k - phaseU n v 0 k.1) = 0
        rw [h k, sub_self, inner_zero_right]
      · rw [h k, sub_self, inner_zero_left]
    · have hzero : (fun t => inner ℂ (q t i) (e t i)) =ᵐ[depthMeasure] fun _ => 0 := by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
        exact mean_pair_zero L hA hn hv heq hell hL R (z t) i hi t ht.le
      rw [integral_congr_ae hzero, integral_zero]
  obtain ⟨hEbound, hQbound⟩ := compare_energy L hell hL R hEL heL hqL hcomp hp
  intro k
  obtain ⟨_, _, hq, _, hDiv, hb, heTrace⟩ := hmodal k
  have hk := (active_iff hn R k.1).mp k.2
  have hqTrace := flux_trace n (phaseFreq k.1) hn.1 (positive_phaseP hn hk.2)
    hq (modal_mem hqL (j k)) hDiv
  rw [hb] at hqTrace
  refine ⟨heTrace.trans ((modal_square_le heL (j k)).trans hEbound), hqTrace.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((modal_square_le hqL (j k)).trans hQbound) (norm_nonneg _)

end BoundaryLayers.BallExact
