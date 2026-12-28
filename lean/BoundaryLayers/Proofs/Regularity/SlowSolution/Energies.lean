/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Construction
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Mean
import BoundaryLayers.Proofs.Regularity.SlowSolution.FluxData
import BoundaryLayers.Proofs.Regularity.SlowSolution.Decay
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Mean energies of the two slow problems. -/

open ContinuousLinearMap

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

private theorem phase_rapid {ι : Type} [Fintype ι] {f : Point d → Vec ι}
    (hf : TorusSmooth f) {k : PhaseMode d} (hk : k ≠ 0) (r : ℕ) :
    Summable (fun c : ℤ => cellWeight (c • k) ^ r * ‖phaseSlice f (c • k)‖) :=
  (summable_phaseSlice hf r).comp_injective (mode_index_injective hk)

private theorem boundarySeries_real {k : PhaseMode d} (hk : PrimitiveVector k)
    {e : Point d} {f : Field d m} (hf : PlaneFunction (direction k) f) (x : Point d) :
    realVector (circleSeries (fun c => phaseSlice f (c • k))
      ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹))) = slowValue (direction k) e f x := by
  ext α
  exact congrArg Complex.re (phaseCircle_trace hk hf (inner ℝ e x) α)

private theorem slow_freq_unit {c : ℤ} (hc : c ≠ 0) {e : Point d} (he : ‖e‖ = 1) :
    ‖slowFreq c e‖ = 1 := by
  rcases lt_or_gt_of_ne hc with h | h
  · simp [slowFreq, Int.sign_eq_neg_one_of_neg h, he]
  · simp [slowFreq, Int.sign_eq_one_of_pos h, he]

private theorem slow_freq_orth (c : ℤ) {n e : Point d} (hne : inner ℝ n e = 0) :
    inner ℝ n (slowFreq c e) = 0 := by
  simp [slowFreq, real_inner_smul_right, hne]

public theorem slow_value_energy {ell : ℝ} {H : Tensor d m}
    (hH : Elliptic ell (fun _ => H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    {e : Point d} (he : ‖e‖ = 1) (hne : inner ℝ (direction k) e = 0)
    {φ ψ : Field d m} (hφ : PlaneFunction (direction k) φ) (hψ : PlaneFunction (direction k) ψ) :
    ValueEnergy H k φ ψ e (∑' c : ℤ, ‖phaseFreq (c • k)‖ * (inner ℂ (phaseSlice ψ (c • k))
      (symbol (tensorMap H) (direction k) (slowFreq c e) (phaseSlice φ (c • k)))).re) := by
  let n := direction k
  let T := tensorMap H
  let a (c : ℤ) := phaseSlice φ (c • k)
  let S (c : ℤ) := symbol T n (slowFreq c e)
  let q (c : ℤ) := (‖phaseFreq (c • k)‖ : ℂ) • S c (a c)
  obtain ⟨w, hw, htrace⟩ := slowSolution_from_coefficients hH hk he hne a (phase_rapid hφ.1 hk.1)
  refine ⟨w, hw, fun x hx => (htrace x hx).1.trans (boundarySeries_real hk hφ x), ?_⟩
  have hT : PhaseAccretive ell ‖T‖ T := tensorMap_accretive hH
  obtain ⟨b, hb, hs⟩ := RegSymbol.proof d m ell ‖T‖ hH.1
  have hq : Summable (fun c => ‖q c‖) := by
    refine ((phase_rapid hφ.1 hk.1 1).mul_left (2 * Real.pi * b⁻¹)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun c => ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp [q, Ball.phaseFreq_zero, cellWeight]
      positivity
    have hS := (hs T n (slowFreq c e) hT (Ball.direction_unit hk.1) (slow_freq_unit hc he)
      (slow_freq_orth c hne)).2.2.1
    have hp : ‖phaseFreq (c • k)‖ ≤ 2 * Real.pi * cellWeight (c • k) := by
      rw [phaseFreq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    dsimp only [q]
    rw [norm_smul, Complex.norm_real, norm_norm, pow_one]
    calc
      _ ≤ (2 * Real.pi * cellWeight (c • k)) * (b⁻¹ * ‖a c‖) :=
        mul_le_mul hp (((S c).le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _)))
          (norm_nonneg _) (by unfold cellWeight; positivity)
      _ = _ := by ring
  have hm := slowMean_circle_pairing hk he hψ q hq
  have heq : (slowMean k e fun x => inner ℝ (slowValue n e ψ x) (conormal (fun _ => H) n w x)) =
      slowMean k e (fun x => inner ℝ (slowValue n e ψ x)
        (realVector (circleSeries q ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹))))) := by
    unfold slowMean
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    have hns : inner ℝ n (s • e) = 0 := by rw [real_inner_smul_right, show inner ℝ n e = 0 from hne, mul_zero]
    change inner ℝ (slowValue n e ψ (s • e)) (conormal (fun _ => H) n w (s • e)) =
      inner ℝ (slowValue n e ψ (s • e))
        (realVector (circleSeries q ((inner ℝ e (s • e) : ℝ) : AddCircle (‖lattice k‖⁻¹))))
    rw [(htrace _ hns).2]
  rw [heq, hm]
  simp only [q, inner_smul_right, Complex.re_ofReal_mul]
  rfl

public theorem slow_flux_energy {ell : ℝ} {H : Tensor d m}
    (hH : Elliptic ell (fun _ => H)) {k : PhaseMode d} (hk : PrimitiveVector k)
    {e : Point d} (he : ‖e‖ = 1) (hne : inner ℝ (direction k) e = 0)
    {J J' : Point d → Vec (Fin d × Fin m)}
    (hJ : PlaneFunction (direction k) J) (hJ' : PlaneFunction (direction k) J') :
    FluxEnergy H k J J' e (∑' c : ℤ, ‖phaseFreq (c • k)‖ *
      (inner ℂ (Complex.I • phaseContract (slowFreq c e) (phaseSlice J' (c • k)))
        (ContinuousLinearMap.inverse (symbol (tensorMap H) (direction k) (slowFreq c e))
          (Complex.I • phaseContract (slowFreq c e) (phaseSlice J (c • k))))).re) := by
  let n := direction k
  let T := tensorMap H
  let q (c : ℤ) := Complex.I • phaseContract (slowFreq c e) (phaseSlice J (c • k))
  let S (c : ℤ) := symbol T n (slowFreq c e)
  let a (c : ℤ) := (S c).inverse (q c)
  have hT : PhaseAccretive ell ‖T‖ T := tensorMap_accretive hH
  obtain ⟨b, hb, hs⟩ := RegSymbol.proof d m ell ‖T‖ hH.1
  have hnorm (c : ℤ) : ‖a c‖ ≤ b⁻¹ * ‖phaseSlice J (c • k)‖ := by
    rcases eq_or_ne c 0 with rfl | hc
    · have hq0 : q 0 = 0 := by
        ext α
        simp [q, slowFreq, phaseContract]
      simp only [a, hq0, map_zero, norm_zero]
      positivity
    have hnξ := slow_freq_unit hc he
    have hsi := (hs T n (slowFreq c e) hT (Ball.direction_unit hk.1) hnξ
      (slow_freq_orth c hne)).2.2.2.1
    have hq : ‖q c‖ ≤ ‖phaseSlice J (c • k)‖ := by
      dsimp only [q]
      rw [norm_smul, Complex.norm_I, one_mul, ← BallLimit.adjoint_normalMap]
      exact (le_opNorm _ _).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((Ball.normalMap_norm_le (m := m) _).trans_eq hnξ)
          (norm_nonneg (phaseSlice J (c • k))))
    exact ((S c).inverse.le_opNorm _).trans (mul_le_mul hsi hq (norm_nonneg _) (inv_nonneg.mpr hb.le))
  have ha (r : ℕ) : Summable (fun c => cellWeight (c • k) ^ r * ‖a c‖) := by
    refine ((phase_rapid hJ.1 hk.1 r).mul_left b⁻¹).of_nonneg_of_le
      (fun _ => by unfold cellWeight; positivity) fun c => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hnorm c) (by unfold cellWeight; positivity)
  obtain ⟨w, hw, htrace⟩ := slowSolution_from_coefficients hH hk he hne a ha
  have hq (c : ℤ) : (‖phaseFreq (c • k)‖ : ℂ) • S c (a c) = phaseSlice (planeDivergence n e J) (c • k) := by
    rw [planeDivergence_slice hk.1 e hJ c]
    rcases eq_or_ne c 0 with rfl | hc
    · simp [Ball.phaseFreq_zero]
    obtain ⟨D, hD, hd⟩ := oneMode_dissipative hH.1 hT (Ball.direction_unit hk.1)
      (slow_freq_unit hc he) (slow_freq_orth c hne)
    obtain ⟨_, _, hInv, _⟩ := forward_propagator hD hd
    exact congrArg ((‖phaseFreq (c • k)‖ : ℂ) • ·) (hInv.self_apply_inverse (q c))
  refine ⟨w, hw, fun x hx => ?_, ?_⟩
  · rw [(htrace x hx).2, slowFlux_eq_planeValue hJ he x]
    change realVector (circleSeries (fun c => (‖phaseFreq (c • k)‖ : ℂ) • S c (a c))
      ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹))) =
      slowValue n e (planeDivergence n e J) x
    rw [show
      (fun c => (‖phaseFreq (c • k)‖ : ℂ) • S c (a c)) =
        (fun c => phaseSlice (planeDivergence n e J) (c • k)) from funext hq]
    exact boundarySeries_real hk (planeDivergence_plane hJ) x
  · have hm := slowMean_circle_pairing hk he (planeDivergence_plane (e := e) hJ') a
      (by simpa using ha 0)
    have heq : (slowMean k e fun x => inner ℝ (slowFlux n e J' x) (w x)) =
        slowMean k e (fun x => inner ℝ (slowValue n e (planeDivergence n e J') x)
          (realVector (circleSeries a ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹))))) := by
      unfold slowMean
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      have hns : inner ℝ n (s • e) = 0 := by rw [real_inner_smul_right, show inner ℝ n e = 0 from hne, mul_zero]
      change inner ℝ (slowFlux n e J' (s • e)) (w (s • e)) =
        inner ℝ (slowValue n e (planeDivergence n e J') (s • e))
          (realVector (circleSeries a ((inner ℝ e (s • e) : ℝ) : AddCircle (‖lattice k‖⁻¹))))
      rw [(htrace _ hns).1, slowFlux_eq_planeValue hJ' he]
    rw [heq, hm]
    refine tsum_congr fun c => ?_
    change _ = (inner ℂ (phaseSlice (planeDivergence n e J') (c • k)) (a c)).re
    rw [planeDivergence_slice hk.1 e hJ' c]
    simp only [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    rfl

end BoundaryLayers.SlowSolutionProof
