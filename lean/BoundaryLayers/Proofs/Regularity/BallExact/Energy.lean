/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.ModalGreen

/-! The error energy estimate. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.BallExact

variable {d m : ℕ}

public abbrev squareIntegral {F : Type*} [Norm F] (u : ℝ → F) : ℝ :=
  ∫ t, ‖u t‖ ^ 2 ∂depthMeasure

@[expose] public def tail (R : ℕ) (E : PhaseSeq d (PhaseGrad d m)) : PhaseSeq d (PhaseGrad d m) :=
  E - arrayExtend (modeBall d R) _ (arrayRestrict (modeBall d R) _ E)

private theorem tail_formula (R : ℕ) (x : PhaseSeq d (PhaseGrad d m)) :
    tail R x = x - ∑ k ∈ modeBall d R, lp.single 2 k (x k) := by
  classical
  rw [tail, extend_sum]
  simp only [restrict_at]
  exact congrArg (fun y : PhaseSeq d (PhaseGrad d m) => x - y)
    (Finset.sum_coe_sort (modeBall d R) (fun k => (lp.single 2 k (x k) : PhaseSeq d (PhaseGrad d m))))

public theorem tail_mem (R : ℕ) {E : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hE : MemLp E 2 depthMeasure) : MemLp (fun t => tail R (E t)) 2 depthMeasure := by
  let T := arrayExtend (modeBall d R) (PhaseGrad d m)
  let V := arrayRestrict (modeBall d R) (PhaseGrad d m)
  let D := ContinuousLinearMap.id ℂ (PhaseSeq d (PhaseGrad d m)) - T.comp V
  change MemLp (D ∘ E) 2 depthMeasure
  exact D.comp_memLp' hE

public theorem tail_limit {E : ℝ → PhaseSeq d (PhaseGrad d m)}
    (hE : MemLp E 2 depthMeasure) :
    Tendsto (fun R => squareIntegral (fun t => tail R (E t))) atTop (𝓝 0) := by
  classical
  have hcofinal : Tendsto (modeBall d) atTop atTop := by
    apply tendsto_atTop.2
    intro S
    exact (eventually_all_finset S).2 (fun k _ => eventually_ball k)
  have hpt (x : PhaseSeq d (PhaseGrad d m)) :
      Tendsto (fun R => ‖tail R x‖ ^ 2) atTop (𝓝 0) := by
    have ht := (lp.hasSum_single (p := 2) (by norm_num) x).comp hcofinal
    have hh := (tendsto_const_nhds (x := x) |>.sub ht).norm.pow 2
    simpa only [Function.comp_def, ← tail_formula, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hh
  suffices h : Tendsto (fun R => squareIntegral (fun t => tail R (E t))) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂depthMeasure)) by simpa only [integral_zero] using h
  apply tendsto_integral_of_dominated_convergence (fun t => ‖E t‖ ^ 2)
    (fun R => (tail_mem R hE).aestronglyMeasurable.norm.pow 2)
    (hE.integrable_norm_pow (p := 2) (by decide)) _ (ae_of_all _ fun t => hpt (E t))
  intro R
  refine ae_of_all _ fun t => ?_
  change ‖‖tail R (E t)‖ ^ 2‖ ≤ ‖E t‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := lp.norm_compl_sum_single (p := 2) (by norm_num) (E t) (modeBall d R)
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [tail_formula, h]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

public theorem finite_pair_integral {B : Finset (PhaseMode d)}
    {q e : ℝ → GB B m} (hq : MemLp q 2 depthMeasure) (he : MemLp e 2 depthMeasure) :
    (∫ t, inner ℂ (q t) (e t) ∂depthMeasure) =
      ∑ k : B, ∫ t, inner ℂ (q t k) (e t k) ∂depthMeasure := by
  rw [show (fun t => inner ℂ (q t) (e t)) = fun t => ∑ k : B, inner ℂ (q t k) (e t k) from
    funext fun t => PiLp.inner_apply (q t) (e t)]
  apply integral_finsetSum
  intro k _
  let p := PiLp.proj (𝕜 := ℂ) 2 (fun _ : B => PhaseGrad d m) k
  exact innerIntegrable (p.comp_memLp' hq) (p.comp_memLp' he)

public theorem compare_energy
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hell : 0 < ell) (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (R : ℕ) {E : ℝ → PhaseSeq d (PhaseGrad d m)} (hE : MemLp E 2 depthMeasure)
    {e q : ℝ → GB (modeBall d R) m} (he : MemLp e 2 depthMeasure) (hq : MemLp q 2 depthMeasure)
    (hcomp : ∀ t > 0, q t = arrayRestrict (modeBall d R) _
      (L (arrayExtend (modeBall d R) _ (e t) - tail R (E t))))
    (hpair : (∫ t, inner ℂ (q t) (e t) ∂depthMeasure) = 0) :
    squareIntegral e ≤ (‖L‖ ^ 2 / ell ^ 2) * squareIntegral (fun t => tail R (E t)) ∧
    squareIntegral q ≤ (2 * ‖L‖ ^ 2 * (‖L‖ ^ 2 / ell ^ 2 + 1)) *
      squareIntegral (fun t => tail R (E t)) := by
  let T := arrayExtend (modeBall d R) (PhaseGrad d m)
  let r := fun t => tail R (E t)
  let M := ‖L‖
  let E₂ := fun t => ‖e t‖ ^ 2
  let Q₂ := fun t => ‖q t‖ ^ 2
  let R₂ := fun t => ‖r t‖ ^ 2
  let P := fun t => (inner ℂ (q t) (e t)).re
  have hM : 0 ≤ M := norm_nonneg _
  have hiE : Integrable E₂ depthMeasure := he.integrable_norm_pow (p := 2) (by decide)
  have hiQ : Integrable Q₂ depthMeasure := hq.integrable_norm_pow (p := 2) (by decide)
  have hiR : Integrable R₂ depthMeasure := (tail_mem R hE).integrable_norm_pow (p := 2) (by decide)
  have hiPair := innerIntegrable hq he
  have hiP : Integrable P depthMeasure := hiPair.re
  have hP : (∫ t, P t ∂depthMeasure) = 0 := by
    rw [show (∫ t, P t ∂depthMeasure) = (∫ t, inner ℂ (q t) (e t) ∂depthMeasure).re
      from integral_re hiPair, hpair, Complex.zero_re]
  have hpoint t (ht : 0 < t) :
      ell ^ 2 * E₂ t ≤ 2 * ell * P t + M ^ 2 * R₂ t := by
    have h₁ := hL (T (e t))
    rw [extend_norm] at h₁
    have h₂ : inner ℂ (T (e t)) (L (T (e t))) =
        inner ℂ (e t) (q t) + inner ℂ (T (e t)) (L (r t)) := by
      rw [hcomp t ht, arrayRestrict, ContinuousLinearMap.adjoint_inner_right]
      simp only [map_sub, inner_sub_right, sub_add_cancel, T, r]
    rw [h₂, Complex.add_re, ← inner_conj_symm (e t) (q t), Complex.conj_re] at h₁
    have h₃ : (inner ℂ (T (e t)) (L (r t))).re ≤ M * ‖e t‖ * ‖r t‖ := by
      have h := re_inner_le_norm (𝕜 := ℂ) (T (e t)) (L (r t))
      rw [extend_norm] at h
      calc
        _ ≤ ‖e t‖ * ‖L (r t)‖ := h
        _ ≤ ‖e t‖ * (M * ‖r t‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm (r t)) (norm_nonneg _)
        _ = _ := by ring
    have h := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_right h₃ _)) (show 0 ≤ 2 * ell by positivity)
    dsimp [E₂, R₂, P]
    nlinarith [sq_nonneg (ell * ‖e t‖ - M * ‖r t‖)]
  have hEbound : squareIntegral e ≤ (M ^ 2 / ell ^ 2) * squareIntegral r := by
    have h := integral_mono_ae (hiE.const_mul (ell ^ 2))
      ((hiP.const_mul (2 * ell)).add (hiR.const_mul (M ^ 2))) (by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
        exact hpoint t ht)
    simp only [Pi.add_apply] at h
    rw [integral_add (hiP.const_mul _) (hiR.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hP, mul_zero, zero_add] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hell), mul_comm]
    exact h
  have hQbound t (ht : 0 < t) : Q₂ t ≤ 2 * M ^ 2 * (E₂ t + R₂ t) := by
    have h₁ : ‖q t‖ ≤ M * (‖e t‖ + ‖r t‖) := by
      rw [hcomp t ht]
      refine (restrict_norm_le _).trans ((L.le_opNorm _).trans ?_)
      apply mul_le_mul_of_nonneg_left _ hM
      change ‖T (e t) - r t‖ ≤ _
      have h := norm_sub_le (T (e t)) (r t)
      change ‖T (e t) - r t‖ ≤ ‖arrayExtend (modeBall d R) (PhaseGrad d m) (e t)‖ + ‖r t‖ at h
      simpa only [extend_norm] using h
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    dsimp [Q₂, E₂, R₂]
    nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg (‖e t‖ - ‖r t‖))]
  refine ⟨hEbound, ?_⟩
  have h := integral_mono_ae hiQ ((hiE.add hiR).const_mul (2 * M ^ 2)) (by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hQbound t ht)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hiE hiR] at h
  refine h.trans ?_
  change 2 * M ^ 2 * (squareIntegral e + squareIntegral r) ≤
    2 * M ^ 2 * (M ^ 2 / ell ^ 2 + 1) * squareIntegral r
  rw [mul_assoc (2 * M ^ 2), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hEbound _) (by positivity)

end BoundaryLayers.BallExact
