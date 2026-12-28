/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.Composition

/-! Derivative estimates for localized pullbacks in the local form. -/

open Set
open scoped ContDiff

namespace BoundaryLayers.LocalForm

variable {E A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The product of a scalar cutoff and a smooth pullback has the same rapid-decay factor. -/
public theorem weighted_pullback_bound {U : Set E} {T : Set A} (hU : IsOpen U) (hT : IsOpen T)
    {w : E → ℝ} {q : E → A} {f : A → F}
    (hw : ContDiffOn ℝ ∞ w U) (hq : ContDiffOn ℝ ∞ q U) (hf : ContDiffOn ℝ ∞ f T)
    (hm : MapsTo q U T) {x : E} (hx : x ∈ U) {j : ℕ} {M A₀ B : ℝ}
    (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hB : 1 ≤ B)
    (hwb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i w x‖ ≤ M)
    (hfb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f (q x)‖ ≤ A₀)
    (hqb : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i q x‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ j (fun y => w y • f (q y)) x‖ ≤
      (2 : ℝ) ^ j * M * (j.factorial * A₀ * B ^ j) := by
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  let S : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hS : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b => le_of_eq (norm_smul a b)
  have he := S.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hw (hf.comp hq hm) hU.uniqueDiffOn hx hj hS
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at he
  refine he.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (M * (j.factorial * A₀ * B ^ j)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      have hle : j - i ≤ j := Nat.sub_le _ _
      have hcomp := Series.norm_iteratedFDeriv_comp_on hU hT hf hq hm hx
        (fun k hk => hfb k (hk.trans hle)) (fun k hk hki => hqb k hk (hki.trans hle))
      have hfac : ((j - i).factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hle
      have hpow := pow_le_pow_right₀ hB hle
      have hcomp' := hcomp.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right hfac hA₀) hpow (by positivity) (by positivity))
      rw [iteratedFDerivWithin_of_isOpen i hU hx,
        iteratedFDerivWithin_of_isOpen (j - i) hU hx, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hwb i hij) hcomp' (norm_nonneg _) hM) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

end BoundaryLayers.LocalForm
