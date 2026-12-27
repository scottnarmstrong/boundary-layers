/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
import BoundaryLayers.Proofs.Expansion.JetCalculus.Conversion
import BoundaryLayers.Proofs.Expansion.JetCalculus.Product
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounded weights in the depth: the powers of `R(1 - exp(-t/R))`. Their derivatives are bounded by powers of `1+t`
uniformly in `R`, and they increase to the powers of `t`. Expansion paper, Lemma 6.3, Step 3. -/

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.WeightedEnergy

/-- The bounded depth. -/
@[expose] public def cut (R t : ℝ) : ℝ := R * (1 - Real.exp (-R⁻¹ * t))

private def decay (R t : ℝ) : ℝ := Real.exp (-R⁻¹ * t)

variable {R : ℝ}

public theorem contDiff_cut (R : ℝ) : ContDiff ℝ ∞ (cut R) := by
  unfold cut
  fun_prop

private theorem contDiff_decay (R : ℝ) : ContDiff ℝ ∞ (decay R) := by
  unfold decay
  fun_prop

private theorem deriv_cut (hR : 1 ≤ R) : deriv (cut R) = decay R := by
  funext t
  have h1 : HasDerivAt (fun t : ℝ => -R⁻¹ * t) (-R⁻¹ * 1) t := (hasDerivAt_id t).const_mul _
  have h2 : HasDerivAt (cut R) (R * -(Real.exp (-R⁻¹ * t) * (-R⁻¹ * 1))) t := (h1.exp.const_sub 1).const_mul R
  rw [h2.deriv, decay]
  have : R ≠ 0 := by positivity
  field_simp

private theorem cut_nonneg (hR : 1 ≤ R) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cut R t := by
  have h1 : 0 ≤ R⁻¹ * t := by positivity
  have h2 : Real.exp (-R⁻¹ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

private theorem cut_le (hR : 1 ≤ R) (t : ℝ) : cut R t ≤ t := by
  have h1 := Real.add_one_le_exp (-R⁻¹ * t)
  have h2 : R * (1 - Real.exp (-R⁻¹ * t)) ≤ R * (R⁻¹ * t) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rwa [mul_inv_cancel_left₀ (by positivity)] at h2

private theorem cut_le_radius (hR : 1 ≤ R) (t : ℝ) : cut R t ≤ R := by
  have h1 := Real.exp_pos (-R⁻¹ * t)
  have h2 : R * (1 - Real.exp (-R⁻¹ * t)) ≤ R * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rwa [mul_one] at h2

private theorem decay_bounds (hR : 1 ≤ R) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ decay R t ∧ decay R t ≤ 1 := by
  have h1 : 0 ≤ R⁻¹ * t := by positivity
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

private theorem smoothNear_of {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (S : Set ℝ) : SmoothNear S φ :=
  ⟨univ, isOpen_univ, subset_univ _, hφ.contDiffOn⟩

private theorem jet_decay (hR : 1 ≤ R) (r : ℕ) :
    JetBound (ContinuousLinearMap.id ℝ ℝ) r (Ici 0) (fun _ => 1) (decay R) := by
  refine JetBound.id_iff.mpr fun i _ t ht => ?_
  have h1 : iteratedDeriv i (decay R) t = (-R⁻¹) ^ i * Real.exp (-R⁻¹ * t) :=
    congrFun (iteratedDeriv_exp_const_mul i (-R⁻¹)) t
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR))).trans
    (decay_bounds hR ht).2

private theorem jet_cut (hR : 1 ≤ R) (r : ℕ) :
    JetBound (ContinuousLinearMap.id ℝ ℝ) r (Ici 0) (fun t => 1 + t) (cut R) := by
  refine JetBound.id_iff.mpr fun i hi t ht => ?_
  have ht' : (0 : ℝ) ≤ t := ht
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (cut_nonneg hR ht)]
    linarith [cut_le hR t]
  | succ i =>
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', deriv_cut hR,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    linarith [JetBound.id_iff.mp (jet_decay hR r) i (by omega) t ht]

private theorem jet_cut_pow (r a : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    JetBound (ContinuousLinearMap.id ℝ ℝ) r (Ici 0) (fun t => C * (1 + t) ^ a) (fun t => cut R t ^ a) := by
  induction a with
  | zero =>
    refine ⟨1, one_pos, fun R _ => JetBound.id_iff.mpr fun i _ t _ => ?_⟩
    simp only [pow_zero, mul_one]
    cases i with
    | zero => simp
    | succ i => simp [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i) (1 : ℝ)]
  | succ a ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2 ^ r * C, by positivity, fun R hR => ?_⟩
    have h1 := (h R hR).mul (jet_cut hR r) (smoothNear_of ((contDiff_cut R).pow a) _) (smoothNear_of (contDiff_cut R) _)
    simp only [pow_succ (cut R _)]
    exact h1.mono fun t _ => le_of_eq (by ring)

private theorem deriv_cut_pow (hR : 1 ≤ R) (n : ℕ) :
    deriv (fun t => cut R t ^ (n + 1)) = fun t => ((n : ℝ) + 1) • (cut R t ^ n * decay R t) := by
  funext t
  have h1 : HasDerivAt (cut R) (decay R t) t := by
    rw [← deriv_cut hR]
    exact ((contDiff_cut R).differentiable (by simp) t).hasDerivAt
  rw [(h1.fun_pow (n + 1)).deriv, smul_eq_mul]
  push_cast
  ring

private theorem jet_deriv_cut_pow (r n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    JetBound (ContinuousLinearMap.id ℝ ℝ) r (Ici 0) (fun t => C * (1 + t) ^ n)
      (deriv fun t => cut R t ^ (n + 1)) := by
  obtain ⟨C, hC, h⟩ := jet_cut_pow r n
  refine ⟨((n : ℝ) + 1) * (2 ^ r * C), by positivity, fun R hR => ?_⟩
  have h1 := ((h R hR).mul (jet_decay hR r) (smoothNear_of ((contDiff_cut R).pow n) _)
    (smoothNear_of (contDiff_decay R) _)).const_smul
      (smoothNear_of (((contDiff_cut R).pow n).mul (contDiff_decay R)) _) ((n : ℝ) + 1)
  rw [deriv_cut_pow hR]
  refine h1.mono fun t _ => le_of_eq ?_
  rw [abs_of_nonneg (by positivity)]
  ring

variable {d : ℕ}

/-- A bound for a function of the depth on the cylinder. -/
private theorem jet_depth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {S : Set ℝ} {B : ℝ → ℝ} {r : ℕ}
    (h : JetBound (ContinuousLinearMap.id ℝ ℝ) r S B φ) :
    JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (Prod.snd ⁻¹' S) (fun z => B z.2) (fun z => φ z.2) :=
  (h.comp_dir_of_norm_le_one (ContinuousLinearMap.snd ℝ (Point d) ℝ) (ContinuousLinearMap.norm_snd_le ..)).comp_linear
    (smoothNear_of hφ S) (ContinuousLinearMap.snd ℝ (Point d) ℝ) (ContinuousLinearMap.id ℝ (Point d × ℝ)) rfl

/-- The weight `cut R ^ (n+1)` and its derivative on the cylinder, uniformly in `R`. The third bound is for the
difference with a constant, at one depth. -/
public theorem jet_weight (d r n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (cylinder d) (fun z => C * (1 + z.2) ^ (n + 1))
        (fun z => cut R z.2 ^ (n + 1)) ∧
      JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r (cylinder d) (fun z => C * (1 + z.2) ^ n)
        (fun z => deriv (fun t => cut R t ^ (n + 1)) z.2) ∧
      ∀ z₀ ∈ cylinder d, JetBound (ContinuousLinearMap.id ℝ (Point d × ℝ)) r {z₀} (fun z => C * (1 + z.2) ^ n)
        (fun z => cut R z.2 ^ (n + 1) - cut R z₀.2 ^ (n + 1)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := jet_cut_pow r (n + 1)
  obtain ⟨C₂, hC₂, h₂⟩ := jet_deriv_cut_pow r n
  refine ⟨C₁ + C₂, by positivity, fun R hR => ?_⟩
  have hw : ContDiff ℝ ∞ fun t => cut R t ^ (n + 1) := (contDiff_cut R).pow _
  have hw' : ContDiff ℝ ∞ (deriv fun t => cut R t ^ (n + 1)) := (contDiff_infty_iff_deriv.mp hw).2
  refine ⟨(jet_depth hw (h₁ R hR)).mono fun z hz => ?_, (jet_depth hw' (h₂ R hR)).mono fun z hz => ?_,
    fun z₀ hz₀ => ?_⟩
  · have h0 : (0 : ℝ) ≤ z.2 := hz
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h0 : (0 : ℝ) ≤ z.2 := hz
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h0 : (0 : ℝ) ≤ z₀.2 := hz₀
    have h3 : JetBound (ContinuousLinearMap.id ℝ ℝ) r {z₀.2} (fun t => (C₁ + C₂) * (1 + t) ^ n)
        (fun t => cut R t ^ (n + 1) - cut R z₀.2 ^ (n + 1)) := by
      refine JetBound.id_iff.mpr fun i hi t ht => ?_
      obtain rfl : t = z₀.2 := ht
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero, sub_self, norm_zero]
        positivity
      | succ i =>
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', deriv_sub_const_fun,
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact (JetBound.id_iff.mp (h₂ R hR) i (by omega) z₀.2 h0).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (jet_depth (hw.sub contDiff_const) h3).mono_set fun z hz => by
      rw [mem_singleton_iff] at hz
      simp [hz]

/-- For each `R` the weight is bounded, together with its derivative. -/
public theorem weight_bounded (hR : 1 ≤ R) (n : ℕ) : ∃ c : ℝ, ∀ t, 0 ≤ t →
    |cut R t ^ (n + 1)| ≤ c ∧ |deriv (fun t => cut R t ^ (n + 1)) t| ≤ c := by
  refine ⟨((n : ℝ) + 1) * R ^ (n + 1), fun t ht => ?_⟩
  have h1 := cut_nonneg hR ht
  have h2 := cut_le_radius hR t
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR0 : 0 ≤ R := by linarith
  constructor
  · rw [abs_of_nonneg (by positivity)]
    calc cut R t ^ (n + 1) ≤ 1 * R ^ (n + 1) := by rw [one_mul]; exact pow_le_pow_left₀ h1 h2 _
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  · obtain ⟨h3, h4⟩ := decay_bounds hR ht
    rw [deriv_cut_pow hR]
    dsimp only
    rw [smul_eq_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc cut R t ^ n * decay R t ≤ R ^ n * R :=
          mul_le_mul (pow_le_pow_left₀ h1 h2 _) (h4.trans hR) h3 (by positivity)
      _ = R ^ (n + 1) := (pow_succ _ _).symm

public theorem tendsto_cut (t : ℝ) : Tendsto (fun k : ℕ => cut ((k : ℝ) + 1) t) atTop (𝓝 t) := by
  have h1 : HasDerivAt (fun s : ℝ => -Real.exp (-s * t)) t 0 := by
    have h2 : HasDerivAt (fun s : ℝ => -s * t) (-1 * t) 0 := (hasDerivAt_id (0 : ℝ)).neg.mul_const t
    have h3 := h2.exp.neg
    convert h3 using 1
    simp
  have h4 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact inv_ne_zero (by positivity)
  refine (h1.tendsto_slope_zero.comp h4).congr fun k => ?_
  simp only [Function.comp_apply, inv_inv, zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul, cut]
  ring

end BoundaryLayers.WeightedEnergy
