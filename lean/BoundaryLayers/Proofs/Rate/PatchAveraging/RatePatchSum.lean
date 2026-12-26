/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.BoundaryAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

noncomputable section

namespace BoundaryLayers

private theorem weighted_cauchy_schwarz {ι : Type*} (S : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * f x * g x) ≤
      Real.sqrt (∑ x ∈ S, w x * f x ^ 2) * Real.sqrt (∑ x ∈ S, w x * g x ^ 2) := by
  have hs := Real.sum_mul_le_sqrt_mul_sqrt S (fun x => Real.sqrt (w x) * f x)
    (fun x => Real.sqrt (w x) * g x)
  simp only [mul_pow] at hs
  have hsq (F : ι → ℝ) : (∑ x ∈ S, Real.sqrt (w x) ^ 2 * F x) = ∑ x ∈ S, w x * F x :=
    Finset.sum_congr rfl fun x hx => by rw [Real.sq_sqrt (hw x hx)]
  rw [hsq (fun x => f x ^ 2), hsq (fun x => g x ^ 2)] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = Real.sqrt (w x) ^ 2 * f x * g x := by rw [Real.sq_sqrt (hw x hx)]
    _ = _ := by ring

private theorem patch_base {d : ℕ} (hd : 2 ≤ d) :
    min 1 ((d - 1 : ℕ) / (2 : ℝ)) / 2 = lowDimensionalBase d := by
  by_cases h : d = 2
  · subst d
    norm_num [lowDimensionalBase]
  · have hd' : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d - 1 by omega)
    simp only [lowDimensionalBase, h, ite_false, min_eq_left (by linarith :
      1 ≤ ((d - 1 : ℕ) / (2 : ℝ)))]

private theorem patch_log_bound {ε σ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hσ : 0 < σ) :
    Real.sqrt ε * bdryLog ε ≤ (3 ^ σ / σ) * ε ^ (1 / 2 - σ) := by
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hi₁ : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε₁
  unfold bdryLog
  calc
    _ ≤ Real.sqrt ε * ((2 + ε⁻¹) ^ σ / σ) := by
      exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hσ) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ε * ((3 * ε⁻¹) ^ σ / σ) := by
      gcongr
      linarith
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hi.le, Real.inv_rpow hε.le,
        ← Real.rpow_neg hε.le, Real.sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add hε]
      ring

/-- Sum the local error budget by weighted Cauchy–Schwarz.
PROOF §6.4, AKMP L1405–1427 and SZ16 L3190–3254. -/
public theorem RatePatchSum.proof : RatePatchSum.Stmt := by
  intro d δ α σ A W N hd _ _ hα _ hσ hA hW hδσ hαexp hNexp
  let L : ℝ := 3 ^ σ / σ
  let D : ℝ := L + 1 + A ^ α
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨3 * Real.sqrt W + D * Real.sqrt A, by positivity, ?_⟩
  intro S a M ε B hε hB
  dsimp only
  intro hsizes htail hmoment hamp
  let h := ε ^ (1 - δ)
  let r := ε ^ (lowDimensionalBase d - σ)
  let w := fun x => a x ^ (d - 1)
  let q := fun x => ratePatchWeight ε (a x)
  have hh : 0 < h := Real.rpow_pos_of_pos hε.1 _
  have hr : 0 < r := Real.rpow_pos_of_pos hε.1 _
  have hw (x) (hx : x ∈ S) : 0 ≤ w x := pow_nonneg (hh.le.trans (hsizes x hx).1) _
  have hexp {t : ℝ} (ht : lowDimensionalBase d - σ ≤ t) : ε ^ t ≤ r :=
    Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 ht
  have hbase : lowDimensionalBase d ≤ 1 / 2 := by
    rw [← patch_base hd]
    linarith [min_le_left (1 : ℝ) ((d - 1 : ℕ) / (2 : ℝ))]
  have hlog : Real.sqrt ε * bdryLog ε ≤ L * r :=
    (patch_log_bound hε.1 hε.2 hσ).trans (mul_le_mul_of_nonneg_left (hexp (by linarith)) hL.le)
  have hsize (x) (hx : x ∈ S) : (a x) ^ α ≤ A ^ α * r := by
    calc
      _ ≤ (A * Real.sqrt h) ^ α :=
        Real.rpow_le_rpow (hh.le.trans (hsizes x hx).1) (hsizes x hx).2.1 hα.le
      _ = A ^ α * ε ^ ((1 - δ) * α / 2) := by
        rw [Real.mul_rpow hA.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hh.le]
        dsimp only [h]
        rw [← Real.rpow_mul hε.1.le]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp hαexp) (Real.rpow_nonneg hA.le _)
  have hbudget (x) (hx : x ∈ S) : ratePatchBudget ε (a x) δ α N ≤ 3 * q x + D * r := by
    have hN := hexp hNexp
    dsimp only [ratePatchBudget, q, D]
    linarith [hsize x hx]
  have hmass : (∑ x ∈ S, w x) ≤ A := by
    classical
    have htail' := htail h hh
    have hf : S.filter (fun x => h ≤ a x) = S := Finset.filter_eq_self.mpr fun x hx => (hsizes x hx).1
    rw [hf, div_self hh.ne', one_pow, min_self, mul_one] at htail'
    exact htail'
  have htest : Real.sqrt (∑ x ∈ S, w x * M x ^ 2) ≤ B :=
    (Real.sqrt_le_sqrt hamp).trans_eq (Real.sqrt_sq hB)
  have hqmoment : Real.sqrt (∑ x ∈ S, w x * q x ^ 2) ≤ Real.sqrt W * r := by
    have hmoment' : (∑ x ∈ S, w x * q x ^ 2) ≤
        W * ε ^ (min 1 ((d - 1 : ℕ) / (2 : ℝ)) - 3 * δ) := by
      simpa only [w, q, mul_comm (ratePatchWeight ε _ ^ 2)] using hmoment
    refine (Real.sqrt_le_sqrt hmoment').trans ?_
    rw [Real.sqrt_mul hW.le, Real.sqrt_eq_rpow (ε ^ _), ← Real.rpow_mul hε.1.le,
      show ∀ t : ℝ, (t - 3 * δ) * (1 / 2) = t / 2 - (3 / 2) * δ by intro; ring,
      patch_base hd]
    exact mul_le_mul_of_nonneg_left (hexp (by linarith)) (Real.sqrt_nonneg _)
  have hweighted : (∑ x ∈ S, w x * M x * q x) ≤ B * (Real.sqrt W * r) :=
    (weighted_cauchy_schwarz S w M q hw).trans
      (mul_le_mul htest hqmoment (Real.sqrt_nonneg _) hB)
  have hunweighted : (∑ x ∈ S, w x * M x) ≤ B * Real.sqrt A := by
    have hs := weighted_cauchy_schwarz S w M (fun _ => 1) hw
    simp only [one_pow, mul_one] at hs
    exact hs.trans (mul_le_mul htest (Real.sqrt_le_sqrt hmass) (Real.sqrt_nonneg _) hB)
  calc
    (∑ x ∈ S, w x * M x * ratePatchBudget ε (a x) δ α N) ≤
        ∑ x ∈ S, w x * M x * (3 * q x + D * r) :=
      Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hbudget x hx) (mul_nonneg (hw x hx) (hsizes x hx).2.2)
    _ = 3 * (∑ x ∈ S, w x * M x * q x) + D * r * (∑ x ∈ S, w x * M x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ 3 * (B * (Real.sqrt W * r)) + D * r * (B * Real.sqrt A) :=
      add_le_add (mul_le_mul_of_nonneg_left hweighted (by norm_num))
        (mul_le_mul_of_nonneg_left hunweighted (mul_nonneg hD.le hr.le))
    _ = (3 * Real.sqrt W + D * Real.sqrt A) * r * B := by ring

end BoundaryLayers
