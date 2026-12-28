/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Mixed Fourier pairings over one period. -/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {p : ℝ} [Fact (0 < p)]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

@[expose] public def circleSeries (a : ℤ → U) (x : AddCircle p) : U :=
  ∑' c : ℤ, fourier (-c) x • a c

omit [Fact (0 < p)] in
public theorem circleSeries_hasSum {a : ℤ → U} (ha : Summable fun c => ‖a c‖) (x : AddCircle p) :
    HasSum (fun c : ℤ => fourier (-c) x • a c) (circleSeries a x) :=
  (Summable.of_norm_bounded ha (by simp [fourier_apply, norm_smul])).hasSum

omit [Fact (0 < p)] in
public theorem circleSeries_continuous {a : ℤ → U} (ha : Summable fun c => ‖a c‖) :
    Continuous (circleSeries (p := p) a) := by
  unfold circleSeries
  apply continuous_tsum (fun c => (map_continuous (fourier (-c))).smul continuous_const) ha
  simp [fourier_apply, norm_smul]

public theorem circleSeries_coeff {a : ℤ → U} (ha : Summable fun c => ‖a c‖) (b : ℤ) :
    fourierCoeff (circleSeries (p := p) a) (-b) = a b := by
  classical
  let F (c : ℤ) (x : AddCircle p) : U := (fourier b x * fourier (-c) x) • a c
  have hF (c : ℤ) : Continuous (F c) :=
    ((map_continuous (fourier b)).mul (map_continuous (fourier (-c)))).smul continuous_const
  have hint (c : ℤ) : Integrable (F c) AddCircle.haarAddCircle :=
    (hF c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (c : ℤ) (x : AddCircle p) : ‖F c x‖ = ‖a c‖ := by
    simp [F, fourier_apply, norm_smul]
  have hs : Summable (fun c => ∫ x, ‖F c x‖ ∂AddCircle.haarAddCircle) := by
    simpa only [hn, integral_const, smul_eq_mul] using
      ha.mul_left ((AddCircle.haarAddCircle (T := p)).real Set.univ)
  have hsum := hasSum_integral_of_summable_integral_norm hint hs
  have hmode (c : ℤ) : (∫ x, F c x ∂AddCircle.haarAddCircle) = if c = b then a b else 0 := by
    change (∫ x : AddCircle p, (fourier b x * fourier (-c) x) • a c ∂AddCircle.haarAddCircle) = _
    rw [integral_smul_const]
    have hh := congrFun (fourierCoeff_fourier (T := p) (-c)) (-b)
    change (∫ x : AddCircle p, fourier (-(-b)) x * fourier (-c) x ∂AddCircle.haarAddCircle) =
      (Pi.single (-c) (1 : ℂ) : ℤ → ℂ) (-b) at hh
    rw [neg_neg] at hh
    rw [hh]
    by_cases hcb : c = b
    · simp [hcb]
    · simp [hcb]
  have hpoint (x : AddCircle p) : (∑' c, F c x) = fourier b x • circleSeries a x := by
    have hh := (circleSeries_hasSum ha x).const_smul (fourier b x)
    simp only [smul_smul] at hh
    exact hh.tsum_eq
  simp_rw [hmode, hpoint] at hsum
  have hsingle : HasSum (fun c : ℤ => if c = b then a b else 0) (a b) :=
    hasSum_ite_eq b (a b)
  simpa only [fourierCoeff, neg_neg] using (hsingle.unique hsum).symm

public theorem mixed_fourier_pairing {f : AddCircle p → U} (hf : Continuous f)
    (a : ℤ → U) (ha : Summable (fun c => ‖a c‖)) :
    HasSum (fun c : ℤ => inner ℂ (fourierCoeff f (-c)) (a c))
      (∫ x : AddCircle p, inner ℂ (f x) (∑' c : ℤ, fourier (-c) x • a c)
        ∂AddCircle.haarAddCircle) := by
  let F (c : ℤ) (x : AddCircle p) : ℂ := inner ℂ (f x) (fourier (-c) x • a c)
  have hF (c : ℤ) : Continuous (F c) := hf.inner ((map_continuous (fourier (-c))).smul continuous_const)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hle (c : ℤ) (x : AddCircle p) : ‖F c x‖ ≤ C * ‖a c‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact mul_le_mul_of_nonneg_right (hC x (Set.mem_univ _)) (norm_nonneg _)
  have hint (c : ℤ) : Integrable (F c) AddCircle.haarAddCircle :=
    (hF c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun c => ∫ x, ‖F c x‖ ∂AddCircle.haarAddCircle) := by
    apply (ha.mul_left C).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro c
    calc
      _ ≤ ∫ _ : AddCircle p, C * ‖a c‖ ∂AddCircle.haarAddCircle :=
        integral_mono (hint c).norm (integrable_const _) (hle c)
      _ = _ := by simp
  have hsum := hasSum_integral_of_summable_integral_norm hint hs
  have hmode (c : ℤ) : (∫ x, F c x ∂AddCircle.haarAddCircle) =
      inner ℂ (fourierCoeff f (-c)) (a c) := by
    have hi : Integrable f AddCircle.haarAddCircle :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [fourierCoeff, neg_neg, ← inner_conj_symm (𝕜 := ℂ) _ (a c), ← integral_inner (hi.fourier_smul c),
        ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    change inner ℂ (f x) (fourier (-c) x • a c) = (starRingEnd ℂ) (inner ℂ (a c) (fourier c x • f x))
    rw [inner_conj_symm, inner_smul_right, inner_smul_left, fourier_neg]
  have hpoint (x : AddCircle p) : (∑' c, F c x) =
      inner ℂ (f x) (∑' c : ℤ, fourier (-c) x • a c) := by
    have ht : Summable (fun c : ℤ => fourier (-c) x • a c) := by
      apply Summable.of_norm
      simpa [fourier_apply, norm_smul] using ha
    exact ((innerSL ℂ (f x)).map_tsum ht).symm
  simp_rw [hmode, hpoint] at hsum
  exact hsum

end BoundaryLayers.SlowSolutionProof
