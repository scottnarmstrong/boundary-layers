/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Profile
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Summing the smoothly extended Fourier modes. -/

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

@[expose] public def oscillatingFlow (g : U →L[ℂ] U) (z : ℝ × ℝ) : U →L[ℂ] U :=
  Complex.exp ((z.1 : ℂ) * Complex.I) • extendedFlow g z.2

private theorem oscillation_smooth : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
  simp_rw [Complex.exp_eq_exp_ℂ, ← smul_eq_mul]
  exact exp_contDiff Complex.I

private theorem oscillation_bounds (r : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ r (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp_rw [Complex.exp_eq_exp_ℂ, ← smul_eq_mul, exp_iteratedDeriv]
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  simp

public theorem oscillatingFlow_smooth (g : U →L[ℂ] U) : ContDiff ℝ ∞ (oscillatingFlow g) :=
  (oscillation_smooth.comp contDiff_fst).smul ((extendedFlow_smooth g).comp contDiff_snd)

private theorem comp_deriv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (L : (ℝ × ℝ) →L[ℝ] ℝ) {r : ℕ} {C : ℝ}
    (hL : ‖L‖ ≤ 1) {z : ℝ × ℝ} (hC : ‖iteratedFDeriv ℝ r f (L z)‖ ≤ C) :
    ‖iteratedFDeriv ℝ r (f ∘ L) z‖ ≤ C := by
  rw [L.iteratedFDeriv_comp_right hf z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans hC

public theorem oscillatingFlow_bounds (g : U →L[ℂ] U) {B : ℝ}
    (hB : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • g)‖ ≤ B) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ r (oscillatingFlow g) z‖ ≤ C := by
  choose C hC hbound using extendedFlow_bounds g hB
  refine ⟨∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * C (r - i), Finset.sum_nonneg (fun i _ => mul_nonneg (by
      positivity) (hC (r - i))), fun z => ?_⟩
  have hf := oscillation_smooth.comp (fst ℝ ℝ ℝ).contDiff
  have hg := (extendedFlow_smooth g).comp (snd ℝ ℝ ℝ).contDiff
  refine (norm_iteratedFDeriv_smul_le hf hg z (by simp : (r : ℕ∞ω) ≤ ∞)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have hleft := comp_deriv_bound oscillation_smooth (fst ℝ ℝ ℝ)
    (opNorm_le_bound _ zero_le_one fun x => by simpa using norm_fst_le x) (oscillation_bounds i z.1)
  have hright := comp_deriv_bound (extendedFlow_smooth g) (snd ℝ ℝ ℝ)
    (opNorm_le_bound _ zero_le_one fun x => by simpa using norm_snd_le x) (hbound (r - i) z.2)
  calc
    _ ≤ (r.choose i : ℝ) * 1 * C (r - i) := by gcongr
    _ = _ := by rw [mul_one]

public theorem smooth_rescaled_sum {J : Type*} (P : J → (ℝ × ℝ) → U →L[ℂ] U)
    (hP : ∀ j, ContDiff ℝ ∞ (P j))
    (hbound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j z, ‖iteratedFDeriv ℝ r (P j) z‖ ≤ C)
    (L : J → X →L[ℝ] ℝ × ℝ) (a : J → U)
    (h : ∀ r : ℕ, Summable fun j => ‖a j‖ * ‖L j‖ ^ r) :
    let f (j : J) (x : X) := P j (L j x) (a j)
    let F (x : X) := ∑' j, f j x
    ContDiff ℝ ∞ F ∧
      ∀ r x, HasSum (fun j => iteratedFDeriv ℝ r (f j) x) (iteratedFDeriv ℝ r F x) := by
  dsimp only
  choose C hC hb using hbound
  let ev (j : J) := (ContinuousLinearMap.apply ℂ U (a j)).restrictScalars ℝ
  have he (j : J) : ‖ev j‖ ≤ ‖a j‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro q
    change ‖q (a j)‖ ≤ ‖a j‖ * ‖q‖
    rw [mul_comm]
    exact q.le_opNorm _
  have hs (j : J) : ContDiff ℝ ∞ (fun x => P j (L j x) (a j)) :=
    (ev j).contDiff.comp ((hP j).comp (L j).contDiff)
  let v (r : ℕ) (j : J) := ‖a j‖ * ‖L j‖ ^ r * C r
  have hv (r : ℕ) : Summable (v r) := (h r).mul_right _
  have hderiv (r : ℕ) (j : J) (x : X) :
      ‖iteratedFDeriv ℝ r (fun x => P j (L j x) (a j)) x‖ ≤ v r j := by
    change ‖iteratedFDeriv ℝ r (ev j ∘ P j ∘ L j) x‖ ≤ _
    rw [(ev j).iteratedFDeriv_comp_left ((hP j).comp (L j).contDiff).contDiffAt (by simp),
      (L j).iteratedFDeriv_comp_right (hP j) x (by simp)]
    refine (norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ r (P j) (L j x)) (fun _ => L j)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    dsimp [v]
    calc
      _ ≤ ‖ev j‖ * (‖iteratedFDeriv ℝ r (P j) (L j x)‖ * ‖L j‖ ^ r) := by gcongr
      _ ≤ ‖a j‖ * (C r * ‖L j‖ ^ r) := mul_le_mul (he j)
        (mul_le_mul_of_nonneg_right (hb r j _) (pow_nonneg (norm_nonneg _) _)) (by positivity) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨contDiff_tsum hs (fun r _ => hv r) (fun r j x _ => hderiv r j x), ?_⟩
  intro r x
  rw [iteratedFDeriv_tsum_apply hs (fun k _ => hv k) (fun k j y _ => hderiv k j y) (by simp)]
  exact (Summable.of_norm_bounded (hv r) (fun j => hderiv r j x)).hasSum

end BoundaryLayers.SlowSolutionProof
