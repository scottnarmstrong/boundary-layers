/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.LayerBounds
public import BoundaryLayers.Statements.Kink.Cells
public import BoundaryLayers.Statements.Kink.Energy
public import BoundaryLayers.Statements.Kink.Profiles
import Mathlib.Analysis.Real.Pi.Bounds

/-! Dirichlet comparison for the scalar example. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

private theorem squareIntegralBound (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∀ r, |g r| ≤ 2 / 49) :
    (∫ r in (0 : ℝ)..1, g r ^ 2) ≤ (2 / 49 : ℝ) ^ 2 := by
  calc
    _ ≤ ∫ _ : ℝ in (0 : ℝ)..1, (2 / 49 : ℝ) ^ 2 :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hg.pow 2).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
        (fun r _ => sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : 0 ≤ (2 / 49 : ℝ))]; exact hb r))
    _ = _ := by simp

private theorem extensionBound (p I J : ℝ) (hp : 0 < p)
    (hI : I ≤ (2 / 49 : ℝ) ^ 2) (hJ : J ≤ (2 / 49 : ℝ) ^ 2) :
    p / (4 * Real.pi) * I + Real.pi * p * J ≤ 5 * p * (2 / 49 : ℝ) ^ 2 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hd : p / (4 * Real.pi) ≤ p := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hp.le (show 0 ≤ 4 * Real.pi - 1 by linarith)]
  calc
    _ ≤ p / (4 * Real.pi) * (2 / 49 : ℝ) ^ 2 +
        Real.pi * p * (2 / 49 : ℝ) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hI (by positivity))
        (mul_le_mul_of_nonneg_left hJ (by positivity))
    _ ≤ 5 * p * (2 / 49 : ℝ) ^ 2 := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hpi4.le hp.le]

private theorem comparisonNumbers (p b L E : ℝ) (hp : 0 < p)
    (hL : (1 / 150 : ℝ) ≤ L) (hL' : L ≤ 1 / 98)
    (hE : E ≤ (51 / 49 : ℝ) * (5 * p * (2 / 49 : ℝ) ^ 2))
    (herr : (b - p * L) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 * E * (Real.pi * p)) :
    p / 400 ≤ b ∧ b ≤ p / 50 := by
  have hs : (b - p * L) ^ 2 ≤ (p / 250) ^ 2 := by
    calc
      _ ≤ _ := herr
      _ ≤ (1 / 50 : ℝ) ^ 2 * ((51 / 49 : ℝ) * (5 * p * (2 / 49 : ℝ) ^ 2)) *
          (Real.pi * p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity))
          (by positivity)
      _ ≤ (1 / 50 : ℝ) ^ 2 * ((51 / 49 : ℝ) * (5 * p * (2 / 49 : ℝ) ^ 2)) *
          (4 * p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Real.pi_lt_four.le hp.le)
          (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg p]
  have ha : |b - p * L| ≤ p / 250 := by
    simpa only [abs_of_nonneg (show 0 ≤ p / 250 by positivity)] using (sq_le_sq.mp hs)
  rw [abs_le] at ha
  constructor <;> linarith [mul_le_mul_of_nonneg_left hL hp.le,
    mul_le_mul_of_nonneg_left hL' hp.le]

public theorem KinkDirichletLayer.of_inputs
    (hGreen : KinkGreen.Stmt) (hEnergy : KinkEnergyAlgebra.Stmt)
    (hPerturb : KinkEnergyPerturbation.Stmt) (hModes : KinkHarmonicModes.Stmt)
    (hCoeff : KinkCoefficient.Stmt) (hExt : KinkExtension.Stmt)
    (hAvg : KinkCoordinateAverage.Stmt) : KinkDirichletLayer.Stmt := by
  intro d i f h hf n hn hp a v hv b
  obtain ⟨hfs, hfp, _, _, _, hfb, hL, hL'⟩ := hf
  obtain ⟨hvc, hve, hvt⟩ := hv
  have ha : ContDiff ℝ ∞ a := hCoeff.2.1.comp (contDiff_piLp_apply 2)
  have hap : Periodic a := by
    intro y z
    change Kink.scalar (y i + (z i : ℝ)) = Kink.scalar (y i)
    simpa using hCoeff.2.2.1.int_mul (z i) (y i)
  have hab (y : Point d) : (49 / 50 : ℝ) ≤ a y ∧ a y ≤ 51 / 50 :=
    hCoeff.1 (y i)
  have habs (y : Point d) : |a y| ≤ 51 / 50 := by
    rw [abs_of_nonneg (by linarith [(hab y).1])]
    exact (hab y).2
  have herr (y : Point d) : |a y - 1| ≤ 1 / 50 := by
    rw [abs_le]
    exact ⟨by linarith [(hab y).1], by linarith [(hab y).2]⟩
  let W := Kink.extension i n (fun r => -f r)
  let w := Kink.extension i n Kink.sine
  obtain ⟨hWc, hWt, hWE⟩ := hExt i n hn hp (fun r => -f r) hfs.neg
    (fun r => congrArg Neg.neg (hfp r))
  obtain ⟨hwc, hwe, hwt, hwE⟩ := hModes i n hn hp Kink.sine (Or.inl rfl)
  change LiftClass n W at hWc
  change LiftClass n w at hwc
  have htrace (θ : Point d) : W (θ, 0) = v (θ, 0) := by
    change Kink.extension i n (fun r => -f r) (θ, 0) = v (θ, 0)
    rw [hWt θ, hvt θ]
    rfl
  have green := hGreen a (51 / 50) ha hap habs n hn v
  have energy := hEnergy a (49 / 50) (51 / 50) ha.continuous (by norm_num) hab n
  have hEq : Kink.pairing a n v v = Kink.pairing a n v W := by
    rw [(green v hvc hvc hve).2, (green W hvc hWc hve).2]
    simp only [htrace]
  obtain ⟨_, hv0, hvlow, hCS, _⟩ := energy v W hvc hWc
  rw [← hEq] at hCS
  have hvW : Kink.pairing a n v v ≤ Kink.pairing a n W W := by
    by_cases hz : Kink.pairing a n v v = 0
    · rw [hz]
      exact (energy W W hWc hWc).2.1
    · exact le_of_not_gt (fun hgt =>
        (not_lt_of_ge hCS) (by
          rw [pow_two]
          exact mul_lt_mul_of_pos_left hgt (lt_of_le_of_ne hv0 (Ne.symm hz))))
  have hWbound : Kink.pairing (fun _ => 1) n W W ≤
      5 * Kink.rho i n * (2 / 49 : ℝ) ^ 2 := by
    change Kink.pairing (fun _ => 1) n (Kink.extension i n (fun r => -f r)) _ ≤ _
    rw [hWE]
    apply extensionBound _ _ _ hp
    · apply squareIntegralBound _ (hfs.neg.continuous_deriv (by simp))
      intro r
      simpa [deriv.neg] using (hfb r).2.2
    · exact squareIntegralBound _ hfs.neg.continuous (fun r => by simpa using (hfb r).2.1)
  have hvbound : Kink.pairing (fun _ => 1) n v v ≤
      (51 / 49 : ℝ) * (5 * Kink.rho i n * (2 / 49 : ℝ) ^ 2) := by
    have hWup := (energy W W hWc hWc).2.2.2.2
    linarith [mul_le_mul_of_nonneg_left hWbound (show 0 ≤ (51 / 50 : ℝ) by norm_num)]
  obtain ⟨hbint, hbEq⟩ := green w hvc hwc hve
  have hwtrace (θ : Point d) : w (θ, 0) 0 = Kink.sine (θ i) := (congrArg (fun x : Value 1 => x 0) (hwt θ).1)
  simp only [hwtrace, mul_comm (Kink.face a n v _)] at hbint hbEq
  have hEw : Kink.pairing (fun _ => 1) n w v =
      Kink.rho i n * (2 * Real.pi * (∫ r in (0 : ℝ)..1, -f r * Kink.sine r)) := by
    have hg := hGreen (fun _ : Point d => 1) 1 contDiff_const
      (fun _ _ => rfl) (fun _ => by norm_num) n hn w v hwc hvc hwe
    rw [hg.2]
    have heq (θ : Point d) : Kink.face (fun _ => 1) n w θ * v (θ, 0) 0 =
        (2 * Real.pi * Kink.rho i n) * (-f (θ i) * Kink.sine (θ i)) := by
      change Kink.face (fun _ => 1) n (Kink.extension i n Kink.sine) θ * _ = _
      rw [(hwt θ).2, hvt θ]
      change _ * (-f (θ i)) = _
      ring
    simp only [heq, average, integral_const_mul]
    have hav := (hAvg i (fun r => -f r * Kink.sine r)
      (hfs.continuous.neg.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).2
    rw [show (∫ y : Point d, -f (y i) * Kink.sine (y i) ∂torus d) = _ from hav]
    ring
  have herror := hPerturb a (1 / 50) ha.continuous herr n v w hvc hwc
  change Kink.pairing (fun _ => 1) n w w = _ at hwE
  rw [hbEq, hEw, hwE] at herror
  exact ⟨hbint, comparisonNumbers _ _ _ _ hp hL hL' hvbound herror⟩

end BoundaryLayers
