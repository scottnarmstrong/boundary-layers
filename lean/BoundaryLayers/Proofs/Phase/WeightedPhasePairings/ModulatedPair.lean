/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted modulated Fourier pairing, NOTE §4 and AKMP L444–468.
The characters use the period-one normalization in Defs.Cell.Torus. -/

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff

namespace BoundaryLayers

variable {d : ℕ}

private theorem weight_one_le (k : PhaseMode d) : 1 ≤ cellWeight k := by
  unfold cellWeight
  linarith [norm_nonneg (lattice k)]

private theorem weight_neg (k : PhaseMode d) : cellWeight (-k) = cellWeight k := by
  have h : lattice (-k) = -lattice k := by
    ext i
    exact Int.cast_neg (k i)
  simp [cellWeight, h]

private theorem weight_add_le (k l : PhaseMode d) :
    cellWeight (k + l) ≤ cellWeight k * cellWeight l := by
  have h : lattice (k + l) = lattice k + lattice l := by
    ext i
    exact Int.cast_add (k i) (l i)
  unfold cellWeight
  rw [h]
  have ht := norm_add_le (lattice k) (lattice l)
  nlinarith [mul_nonneg (norm_nonneg (lattice k)) (norm_nonneg (lattice l))]

private theorem weight_ratio (s : ℤ) (k l : PhaseMode d) :
    phaseWeight 1 s k ≤ cellWeight l ^ s.natAbs * phaseWeight 1 s (-k-l) := by
  have h₁ : cellWeight k ≤ cellWeight l * cellWeight (-k-l) := by
    have h := weight_add_le l (-k-l)
    rw [show l + (-k-l) = -k by abel, weight_neg] at h
    exact h
  have h₂ : cellWeight (-k-l) ≤ cellWeight l * cellWeight k := by
    have h := weight_add_le (-l) (-k)
    rw [weight_neg l, weight_neg k] at h
    rw [show -l + -k = -k-l by abel] at h
    exact h
  simp only [phaseWeight, one_mul]
  change cellWeight k ^ s ≤ cellWeight l ^ s.natAbs * cellWeight (-k-l) ^ s
  cases s with
  | ofNat n =>
    change cellWeight k ^ (n : ℤ) ≤ cellWeight l ^ n * cellWeight (-k-l) ^ (n : ℤ)
    rw [zpow_natCast, zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith [weight_one_le k]) h₁ n
  | negSucc n =>
    simp only [Int.natAbs_negSucc, zpow_negSucc, Nat.succ_eq_add_one, ← div_eq_mul_inv]
    have hk : 0 < cellWeight k ^ (n+1) := pow_pos (by linarith [weight_one_le k]) _
    have hj : 0 < cellWeight (-k-l) ^ (n+1) := pow_pos (by linarith [weight_one_le (-k-l)]) _
    rw [← one_div, div_le_div_iff₀ hk hj, one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith [weight_one_le (-k-l)]) h₂ _

private theorem coeff_decay (u : Point d → ℂ) (hu : TorusSmooth u) (r : ℕ) :
    Summable (fun k => cellWeight k ^ r * ‖cellCoeff u k‖) := by
  obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d u hu).2 (r+d+2)
  obtain ⟨C, _, hC⟩ := TorusFourierDecay.proof d r
  exact (hC u B hu hB).1

private theorem coeff_square_sum (u : Point d → ℂ) (hu : TorusSmooth u) (s : ℤ) :
    Summable (fun k => (phaseWeight 1 s k * ‖cellCoeff u k‖)^2) := by
  let b := fun k => cellWeight k ^ s.natAbs * ‖cellCoeff u k‖
  have hb : Summable b := coeff_decay u hu _
  have hb₀ (k) : 0 ≤ b k := mul_nonneg (pow_nonneg (by linarith [weight_one_le k]) _) (norm_nonneg _)
  have hw (k : PhaseMode d) : 0 ≤ phaseWeight 1 s k := by unfold phaseWeight; positivity
  have hle (k) : phaseWeight 1 s k * ‖cellCoeff u k‖ ≤ b k := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [phaseWeight, one_mul]
    change cellWeight k ^ s ≤ cellWeight k ^ s.natAbs
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (weight_one_le k) Int.le_natAbs
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hb.mul_left (∑' k, b k))
  intro k
  calc
    _ ≤ b k ^ 2 := pow_le_pow_left₀ (mul_nonneg (hw k) (norm_nonneg _)) (hle k) 2
    _ ≤ (∑' j, b j) * b k := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hb.le_tsum k (fun j _ => hb₀ j)) (hb₀ k)

private theorem coeff_point_bound (u : Point d → ℂ) (hu : TorusSmooth u) (s : ℤ)
    (k : PhaseMode d) : phaseWeight 1 s k * ‖cellCoeff u k‖ ≤ phaseNorm s (cellCoeff u) := by
  have h := (coeff_square_sum u hu s).le_tsum k (fun j _ => sq_nonneg _)
  unfold phaseNorm
  exact (Real.le_sqrt (by unfold phaseWeight; positivity) (tsum_nonneg fun _ => sq_nonneg _)).2 h

private theorem modulated_sum (a u : Point d → ℂ) (ha : TorusSmooth a) (hu : TorusSmooth u)
    (k : PhaseMode d) :
    HasSum (fun l => cellCoeff a l * cellCoeff u (-k-l))
      (average fun y => u y * a y * cellCharacter k y) := by
  let F (l : PhaseMode d) (y : Point d) :=
    u y * (cellCoeff a l * cellCharacter l y) * cellCharacter k y
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  obtain ⟨B, hB₀, hB⟩ := (TorusSmoothData.proof d u hu).2 0
  have huB (y) : ‖u y‖ ≤ B := hB [] (by simp) y
  have hnorm (l y) : ‖F l y‖ = ‖u y‖ * ‖cellCoeff a l‖ := by
    simp [F, (TorusCharacterCalc.proof d _).2.1]
  have hint (l) : Integrable (F l) (torus d) := by
    have hc : Continuous (F l) := (hu.1.continuous.mul
      (continuous_const.mul (TorusCharacterCalc.proof d l).1.1.continuous)).mul
        (TorusCharacterCalc.proof d k).1.1.continuous
    exact Integrable.of_bound hc.aestronglyMeasurable (B * ‖cellCoeff a l‖)
      (Filter.Eventually.of_forall fun y => by rw [hnorm]; gcongr; exact huB y)
  have hsum : Summable (fun l => ∫ y, ‖F l y‖ ∂torus d) := by
    have hd : Summable (fun l => ‖cellCoeff a l‖) := by simpa using coeff_decay a ha 0
    simp_rw [hnorm, integral_mul_const]
    exact hd.mul_left _
  have heq (l) : (∫ y, F l y ∂torus d) = cellCoeff a l * cellCoeff u (-k-l) := by
    change (∫ y, F l y ∂torus d) = cellCoeff a l *
      (∫ y, cellCharacter (-(-k-l)) y * u y ∂torus d)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    have hc : cellCharacter (-(-k-l)) y = cellCharacter l y * cellCharacter k y := by
      rw [show -(-k-l) = l+k by abel]
      exact UnitAddTorus.mFourier_add
    rw [hc]
    dsimp [F]
    ring
  have hp (y) : HasSum (fun l => F l y) (u y * a y * cellCharacter k y) :=
    ((TorusFourierInversion.proof d a ha y).mul_left (u y)).mul_right (cellCharacter k y)
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  simp_rw [heq] at h
  convert h using 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hp y).tsum_eq.symm)

public theorem PhaseModulatedPair.proof : PhaseModulatedPair.Stmt := by
  intro d s
  obtain ⟨C, hC, hdec⟩ := TorusFourierDecay.proof d s.natAbs
  refine ⟨s.natAbs+d+2, C, hC, ?_⟩
  intro a u B ha hB hu k
  let v : Point d → ℂ := fun y => (u y : ℂ)
  have hv : TorusSmooth v := ⟨Complex.ofRealCLM.contDiff.comp hu.1,
    fun y z => congrArg Complex.ofReal (hu.2 y z)⟩
  have hs := (modulated_sum a v ha hv k).mul_left (phaseWeight 1 s k : ℂ)
  have h₀ (j : PhaseMode d) : 0 ≤ phaseWeight 1 s j := by unfold phaseWeight; positivity
  have hN : 0 ≤ phaseNorm s (cellCoeff v) := Real.sqrt_nonneg _
  have hbound (l : PhaseMode d) :
      ‖(phaseWeight 1 s k : ℂ) * (cellCoeff a l * cellCoeff v (-k-l))‖ ≤
        phaseNorm s (cellCoeff v) * (cellWeight l ^ s.natAbs * ‖cellCoeff a l‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h₀ k)]
    calc
      _ ≤ (cellWeight l ^ s.natAbs * phaseWeight 1 s (-k-l)) *
          (‖cellCoeff a l‖ * ‖cellCoeff v (-k-l)‖) := by gcongr; exact weight_ratio s k l
      _ = (phaseWeight 1 s (-k-l) * ‖cellCoeff v (-k-l)‖) *
          (cellWeight l ^ s.natAbs * ‖cellCoeff a l‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (coeff_point_bound v hv s _) (by
        exact mul_nonneg (pow_nonneg (by linarith [weight_one_le l]) _) (norm_nonneg _))
  have hd := hdec a B ha hB
  have hb := hd.1.mul_left (phaseNorm s (cellCoeff v))
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hb
  change phaseWeight 1 s k * ‖average (fun y => v y * a y * cellCharacter k y)‖ ≤ _
  calc
    _ = ‖(phaseWeight 1 s k : ℂ) * average (fun y => v y * a y * cellCharacter k y)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h₀ k)]
    _ ≤ ∑' l, ‖(phaseWeight 1 s k : ℂ) * (cellCoeff a l * cellCoeff v (-k-l))‖ := by
      rw [← hs.tsum_eq]
      exact norm_tsum_le_tsum_norm hn
    _ ≤ ∑' l, phaseNorm s (cellCoeff v) * (cellWeight l ^ s.natAbs * ‖cellCoeff a l‖) :=
      hn.tsum_le_tsum hbound hb
    _ ≤ C * B * phaseNorm s (cellCoeff v) := by
      rw [tsum_mul_left, mul_comm (phaseNorm s (cellCoeff v))]
      exact mul_le_mul_of_nonneg_right hd.2 hN

end BoundaryLayers
