/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.Assembly
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.ReferenceBallAndCaps
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Derivatives at the center of the unit ball of solutions without source. Expansion paper, (4.3), as used in the
proof of Lemma 6.2. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Decay

variable {d m : ℕ}

/-- The bounds on one cell hold everywhere. -/
public theorem coefficientBound_global {A : Coeff d m} (hA : SmoothCoefficients A) {k : ℕ} {M : ℝ}
    (h : CoefficientBound k M A) (r : ℕ) (hr : r ≤ k) (y : Point d) (i j : Fin d) (α β : Fin m) :
    ‖iteratedFDeriv ℝ r (fun z => A z i j α β) y‖ ≤ M := by
  set q : Fin d → ℤ := fun l => ⌊y l⌋ with hq
  set c : Point d := y - lattice q with hc
  have hcm : c ∈ cell d := by
    intro l
    have : c l = Int.fract (y l) := rfl
    rw [this]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hy : y = c + lattice q := by
    rw [hc, sub_add_cancel]
  have hp : (fun z => A (z + lattice q) i j α β) = fun z => A z i j α β := by
    funext z
    rw [hA.1 z q]
  have h1 : iteratedFDeriv ℝ r (fun z => A z i j α β) y = iteratedFDeriv ℝ r (fun z => A z i j α β) c := by
    rw [hy, ← iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z => A z i j α β) r (lattice q) c, hp]
  rw [h1]
  exact h r hr c hcm i j α β

/-- Derivatives at the center of a solution of the equation without source in the unit ball. -/
public theorem interior_derivative (d m n : ℕ) (hd : 2 ≤ d) (ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      (∀ r ≤ n + d + 5, ∀ x i j α β, ‖iteratedFDeriv ℝ r (fun z => A z i j α β) x‖ ≤ M) →
      ∀ u : Field d m, SmoothNear (Metric.closedBall 0 1) u →
        EqOn (ellipticOp A u) 0 (Metric.ball 0 1) →
        ∀ P : ℝ, 0 ≤ P → (∀ x ∈ Metric.ball (0 : Point d) 1, ‖u x‖ ≤ P) →
          ‖iteratedFDeriv ℝ n u 0‖ ≤ C * P := by
  obtain ⟨Ω, hΩ⟩ := UnitBallDomain.referenceBall d hd
  obtain ⟨C, hC, hloc⟩ := LocalSmoothEstimate.proof Ω n hd ell M hell hM
  set V := Real.sqrt ((volume.restrict (Metric.ball (0 : Point d) 1)).real univ) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨C * V + 1, by positivity, ?_⟩
  intro A hA hAs hAb u hu heq P hP hsup
  have hclass : InDomainClass Ω Ω.interior Ω.normal := by
    left
    refine ⟨1, le_rfl, 0, ?_, ?_⟩
    · simp [dilatedDomain]
    · intro x _
      simp
  have hcl : closure Ω.interior = Metric.closedBall 0 1 := by rw [hΩ, closure_ball _ one_ne_zero]
  have hfr : frontier Ω.interior ∩ Metric.ball (0 : Point d) 1 = ∅ := by
    rw [hΩ, frontier_ball _ one_ne_zero]
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := mem_sphere_zero_iff_norm.1 hx.1
    have h2 := mem_ball_zero_iff.1 hx.2
    linarith
  have hball : Ω.interior ∩ Metric.ball (0 : Point d) 1 = Metric.ball 0 1 := by rw [hΩ, inter_self]
  have h0 : (0 : Point d) ∈ closure Ω.interior := by
    rw [hcl]
    exact Metric.mem_closedBall_self zero_le_one
  have hz : SmoothNear (closure Ω.interior ∩ Metric.ball 0 1) (0 : Field d m) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hzb : ScaledDerivBound (n + d + 5) 1 (closure Ω.interior ∩ Metric.ball 0 1) 0 (0 : Field d m) := by
    intro j _ x _
    rw [iteratedFDeriv_zero]
    simp
  have hu' : SmoothNear (closure (Ω.interior ∩ Metric.ball 0 1)) u := by
    rw [hball, closure_ball _ one_ne_zero]
    exact hu
  have h := hloc Ω.interior Ω.normal hclass .dirichlet 0 1 A 0 0 u 0 0 h0 one_pos (Or.inl one_le_two)
    hA le_rfl le_rfl
    (fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hAs.2 i j α β).contDiffOn⟩)
    (fun i j α β r hr x _ => by
      rw [one_pow, one_mul]
      exact hAb r hr x i j α β)
    hu' hz hz hzb hzb (by rwa [hball]) (by
      change EqOn u 0 (frontier Ω.interior ∩ Metric.ball 0 1)
      rw [hfr]
      exact eqOn_empty _ _)
  simp only at h
  rw [hball] at h
  obtain ⟨hmem, hb⟩ := h
  have hx : (0 : Point d) ∈ closure Ω.interior ∩ Metric.ball 0 (1 / 2) :=
    ⟨h0, Metric.mem_ball_self (by norm_num)⟩
  have h1 := hb n le_rfl 0 hx
  rw [one_pow, one_mul, Real.one_rpow, one_mul, mul_zero, add_zero, add_zero] at h1
  have h2 : normLp 2 (volume.restrict (Metric.ball (0 : Point d) 1)) u ≤ V * P := by
    have h3 : exponent 2 = 2 := by norm_num [exponent]
    unfold normLp
    rw [h3]
    have := lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num) hmem.aestronglyMeasurable
    rw [show ((2 : NNReal) : ℝ≥0∞) = 2 from rfl] at this
    rw [this]
    have h4 : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂volume.restrict (Metric.ball (0 : Point d) 1) :=
      integral_nonneg fun _ => sq_nonneg _
    simp only [NNReal.coe_ofNat, Real.rpow_two]
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Point d) 1)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact measure_ball_lt_top⟩
    have h5 : (∫ x, ‖u x‖ ^ 2 ∂volume.restrict (Metric.ball (0 : Point d) 1)) ≤ (V * P) ^ 2 := by
      refine (integral_mono_ae ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem)
        (integrable_const (P ^ 2)) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact pow_le_pow_left₀ (norm_nonneg _) (hsup x hx) 2
      · rw [integral_const, smul_eq_mul, mul_pow, hV, Real.sq_sqrt measureReal_nonneg]
    refine (Real.rpow_le_rpow h4 h5 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hV0 hP)]
    norm_num
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hC.le).trans ?_)
  nlinarith

end BoundaryLayers.Decay
