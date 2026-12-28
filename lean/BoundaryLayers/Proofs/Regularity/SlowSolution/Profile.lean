/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth extension of the mode propagators. -/

open Set Filter NormedSpace
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

public theorem exp_iteratedDeriv (g : A) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => exp ((t : ℂ) • g)) =
      fun t : ℝ => g ^ r * exp ((t : ℂ) • g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : HasDerivAt (fun u : ℝ => exp ((u : ℂ) • g))
        (g * exp ((t : ℂ) • g)) t := hasDerivAt_exp_smul_const' g t
    rw [(hd.const_mul (g ^ r)).deriv, pow_succ, mul_assoc]

public theorem exp_contDiff (g : A) :
    ContDiff ℝ ∞ (fun t : ℝ => exp ((t : ℂ) • g)) := by
  rw [contDiff_infty]
  intro r
  apply contDiff_nat_iff_iteratedDeriv.mpr
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => exp ((u : ℂ) • g))
      (g * exp ((t : ℂ) • g)) t := hasDerivAt_exp_smul_const' g t
  have hf (j : ℕ) : Differentiable ℝ (iteratedDeriv j (fun t : ℝ => exp ((t : ℂ) • g))) := by
    rw [exp_iteratedDeriv]
    exact fun t => ((hd t).const_mul (g ^ j)).differentiableAt
  exact ⟨fun j _ => (hf j).continuous, fun j _ => hf j⟩

@[expose] public def extendedFlow (g : A) (t : ℝ) : A :=
  (Real.smoothTransition (2 + 2 * t) : ℂ) • exp ((t : ℂ) • g)

public theorem extendedFlow_smooth (g : A) : ContDiff ℝ ∞ (extendedFlow g) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 + 2 * t)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold extendedFlow
  exact (Complex.ofRealCLM.contDiff.comp h).smul (exp_contDiff g)

omit [CompleteSpace A] in
public theorem extendedFlow_near {t : ℝ} (ht : -1 / 2 < t) (g : A) :
    extendedFlow g =ᶠ[𝓝 t] fun s : ℝ => exp ((s : ℂ) • g) := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have h : 1 ≤ 2 + 2 * s := by
    have := mem_Ioi.mp hs
    linarith
  simp [extendedFlow, Real.smoothTransition.one_of_one_le h]

public theorem extendedFlow_bounds (g : A) {B : ℝ}
    (hB : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • g)‖ ≤ B) (r : ℕ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ t, ‖iteratedFDeriv ℝ r (extendedFlow g) t‖ ≤ C := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    ((extendedFlow_smooth g).continuous_iteratedFDeriv (by simp : (r : ℕ∞) ≤ ∞)).continuousOn
  refine ⟨max 0 (max D (‖g ^ r‖ * B)), le_max_left _ _, fun t => ?_⟩
  by_cases ht : 0 ≤ t
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, (extendedFlow_near (by linarith) g).iteratedDeriv_eq,
      exp_iteratedDeriv]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _))).trans
        (le_max_of_le_right (le_max_right _ _))
  by_cases hlow : -2 ≤ t
  · exact (hD t ⟨hlow, le_of_not_ge ht⟩).trans (le_max_of_le_right (le_max_left _ _))
  · have hloc : extendedFlow g =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge hlow)] with s hs
      have h : 2 + 2 * s ≤ 0 := by
        have := mem_Iio.mp hs
        linarith
      simp [extendedFlow, Real.smoothTransition.zero_of_nonpos h]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hloc.iteratedDeriv_eq]
    simp

end BoundaryLayers.SlowSolutionProof
