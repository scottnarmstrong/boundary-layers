/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Responses
public import BoundaryLayers.Proofs.Regularity.LaminateCells.Currents
import BoundaryLayers.Proofs.Regularity.LaminateCells.Fourier
import all BoundaryLayers.Proofs.Regularity.DenseKinks.DirichletCone
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannEnergy
import BoundaryLayers.Proofs.Regularity.SlowSolution.Main
import BoundaryLayers.Proofs.Kink.CoordinateIntegrationAndTrig.CoordinateTrig
import BoundaryLayers.Proofs.Regularity.Ball.Layer

/-! Evaluation of the homogenized pole energies. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace BoundaryLayers.LaminateCells

variable {d : ℕ}

public theorem dirichlet_energy {i : Fin d} {f : ℝ → ℝ} {η ell : ℝ}
    {χ : Corrector d 1} {H : Tensor d 1}
    (hH : Kink.CellProfile i f (√(1 - η ^ 2)) χ H)
    (he : Elliptic ell (fun _ : Point d => H)) (hη : |η| < 1) (hη₀ : η ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hder : ∀ s, HasDerivAt f (√(1 - η ^ 2) / scalar η s - 1) s)
    {w : Point d} (hw : ‖w‖ = 1) (hw₀ : w i = 0) :
    ValueEnergy H (axis i) (Kink.profile i Kink.sine) (Kink.profile i (fun s => -f s)) w
      (√√(1 - η ^ 2) * ((1 - √(1 - η ^ 2)) / η)) := by
  let φ := Kink.profile i Kink.sine
  let ψ := Kink.profile i (fun s => -f s)
  have hs : ContDiff ℝ ∞ Kink.sine :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsp : Function.Periodic Kink.sine 1 := by
    intro s
    unfold Kink.sine
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hφ : PlaneFunction (direction (axis i)) φ :=
    direction_axis i ▸ (axis_layer (fun _ => H) i hs hsp).1
  have hψ : PlaneFunction (direction (axis i)) ψ :=
    direction_axis i ▸ (axis_layer (fun _ => H) i hf.neg (fun s => congrArg Neg.neg (hp s))).1
  have ho : inner ℝ (direction (axis i)) w = 0 := by rw [direction_axis, inner_axis, hw₀]
  have h := (RegSlowSolution.proof d 1 ell H (axis i) w he (axis_primitive i) hw ho).1 φ ψ hφ hψ
  have hσ (c : ℤ) (hc : c ≠ 0) :
      symbol (tensorMap H) (direction (axis i)) (slowFreq c w) =
        ((√√(1 - η ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (PhaseVec (Fin 1)) := by
    rw [direction_axis]
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · rw [show slowFreq c w = w by simp [slowFreq, Int.sign_eq_neg_one_of_neg hlt]]
      exact symbol_at_axis hH he hw hw₀
    · rw [show slowFreq c w = -w by simp [slowFreq, Int.sign_eq_one_of_pos hgt]]
      exact symbol_at_axis hH he (norm_neg w ▸ hw) (by simpa using hw₀)
  convert h using 1
  symm
  calc
    _ = √√(1 - η ^ 2) *
        ∑' c : ℤ, ‖phaseFreq (c • axis i)‖ *
          (inner ℂ (phaseSlice φ (c • axis i)) (phaseSlice ψ (c • axis i))).re := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro c
      by_cases hc : c = 0
      · subst c
        simp only [zero_smul, Ball.phaseFreq_zero, norm_zero, zero_mul, mul_zero]
      · rw [hσ c hc]
        simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, Complex.re_ofReal_mul]
        rw [show (inner ℂ (phaseSlice ψ (c • axis i)) (phaseSlice φ (c • axis i))).re =
          (inner ℂ (phaseSlice φ (c • axis i)) (phaseSlice ψ (c • axis i))).re by
            simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
              Complex.mul_re, Complex.conj_re, Complex.conj_im]
            ring]
        ring
    _ = _ := by
      rw [sine_weighted_pair i hf.neg (fun s => congrArg Neg.neg (hp s))]
      have hm := sine_moment hη hη₀ hf.continuous hp hder
      simp_rw [mul_neg, mul_comm (Kink.sine _) (f _), intervalIntegral.integral_neg]
      rw [← hm]
      ring

public theorem neumann_energy {i j k : Fin d} {f : ℝ → ℝ} {η ell : ℝ}
    {χ : Corrector d 1} {H : Tensor d 1}
    (hH : Kink.CellProfile i f (√(1 - η ^ 2)) χ H)
    (he : Elliptic ell (fun _ : Point d => H)) (hj : j ≠ i)
    {w : Point d} (hw : ‖w‖ = 1) (hw₀ : w i = 0) :
    FluxEnergy H (axis i)
      (boundaryCurrent (basis i) (potential i j 1))
      (boundaryCurrent (basis i) (potential i k (η / (2 * Real.pi)))) w
      (if k = i then 0 else η * w j * w k / (2 * √√(1 - η ^ 2))) := by
  let J := boundaryCurrent (basis i) (potential i j 1)
  let J' := boundaryCurrent (basis i) (potential i k (η / (2 * Real.pi)))
  have hJ : PlaneFunction (direction (axis i)) J :=
    direction_axis i ▸ (potential_current (fun _ => H) i j 1).1
  have hJ' : PlaneFunction (direction (axis i)) J' :=
    direction_axis i ▸ (potential_current (fun _ => H) i k (η / (2 * Real.pi))).1
  have hi : ‖(basis i : Point d)‖ = 1 := by simp [basis]
  have ho : inner ℝ (direction (axis i)) w = 0 := by rw [direction_axis, inner_axis, hw₀]
  have hsym (j k : Fin d) : H j k = H k j := by
    by_cases h : j = k
    · subst j
      rfl
    · rw [hH.2, hH.2, ite_eq_right h, ite_eq_right (Ne.symm h)]
  have h := DenseKinks.neumann_scalar_energy RegSlowSolution.proof he hsym (axis_primitive i)
    (direction_axis i ▸ hi) hw ho hJ hJ'
  have hden : √(scalarForm H (direction (axis i)) (direction (axis i)) * scalarForm H w w -
      scalarForm H (direction (axis i)) w ^ 2) = √√(1 - η ^ 2) := by
    rw [direction_axis, scalarForm_laminate hH, scalarForm_laminate hH, scalarForm_laminate hH]
    have hinner := (inner_axis i w).trans hw₀
    simp only [hinner, real_inner_self_eq_norm_sq, hi, hw, hw₀]
    simp [basis]
  rw [hden] at h
  convert h using 1
  unfold DenseKinks.weightedPair J J'
  simp_rw [current_phaseContract]
  have hs : ContDiff ℝ ∞ Kink.sine :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsp : Function.Periodic Kink.sine 1 := by
    intro s
    unfold Kink.sine
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hsin2 : (∫ s in (0 : ℝ)..1, Kink.sine s * Kink.sine s) = 1 / 2 := by
    rw [← (KinkCoordinateAverage.proof i (fun s => Kink.sine s * Kink.sine s)
      (hs.continuous.mul hs.continuous)).2]
    simpa only [pow_two] using (KinkTrigAverage.proof i).2.2.2.2
  by_cases hki : k = i
  · simp [hki]
  · rw [ite_eq_right hki]
    simp only [ite_eq_right hki, ite_eq_right hj, one_mul]
    let S := phaseSlice (Kink.profile i Kink.sine)
    let b := η / (2 * Real.pi) * w k
    have hterm (c : ℤ) :
        ‖phaseFreq (c • axis i)‖ * (inner ℂ (b • S (c • axis i)) (w j • S (c • axis i))).re =
          (b * w j) * (‖phaseFreq (c • axis i)‖ *
            (inner ℂ (S (c • axis i)) (S (c • axis i))).re) := by
      simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right]
      rw [Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
    change _ = _ * (∑' c : ℤ, ‖phaseFreq (c • axis i)‖ *
      (inner ℂ (b • S (c • axis i)) (w j • S (c • axis i))).re)
    simp_rw [hterm]
    dsimp only [S, b]
    rw [tsum_mul_left, sine_weighted_pair i hs hsp, hsin2]
    field_simp [Real.pi_ne_zero]

end BoundaryLayers.LaminateCells
