/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Finite
public import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Weighted
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

/-! Uniform finite Dirichlet gradient bounds. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallLimit

variable {d m : ℕ}

@[expose] public section

/-- The zero-extended gradient of the finite Dirichlet solution. -/
def ballDirichletGradient (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseVec (Fin m))) (t : ℝ) :
    PhaseSeq d (PhaseGrad d m) :=
  arrayExtend (modeBall d R) _ ((ballOps L R (activeModes R n) n).gradient (ballState L R n x t))

end

public theorem dirichlet_mode_energy {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) (f : Field d m) (hf : TorusSmooth f)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j) (N : ℕ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (R : ℕ) (j : PhaseMode d) (s : ℝ), 0 ≤ s →
      (∫ t in Ioi s, ‖ballDirichletGradient L R (direction k) x t j‖ ^ 2) ≤
        C * ((1 + ‖lattice j‖) ^ N)⁻¹ ^ 2 * Real.exp (-(κ * s)) := by
  have hell := he.1
  let n := direction k
  let γ := 2 * Real.pi / ‖lattice k‖
  have hγ : 0 < γ := by
    have hkn : lattice k ≠ 0 := by
      intro h
      apply hk
      funext i
      have hh := congrArg (fun p : Point d => p i) h
      exact_mod_cast (show ((k i : ℤ) : ℝ) = 0 from hh)
    exact div_pos (by positivity) (norm_pos_iff.mpr hkn)
  have hn : ‖n‖ = 1 := direction_norm hk
  obtain ⟨r₀, h₀⟩ := operator_zero d
  obtain ⟨r₁, h₁⟩ := weighted d (N : ℤ)
  obtain ⟨r₂, h₂⟩ := weighted_depth d (N : ℤ)
  obtain ⟨M, hM, hbd⟩ := RateCoefficientFinite.proof A (max (max r₀ r₁) r₂) hA
  obtain ⟨K, _, h₀⟩ := h₀ m ell M he.1 hM.le
  obtain ⟨hLK, hac⟩ := h₀ A L hA he
    (fun j hj => hbd j (hj.trans ((le_max_left r₀ r₁).trans (le_max_left _ _)))) hL
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ m ell M he.1 hM.le
  obtain ⟨C₂, κ, hC₂, hκ, h₂⟩ := h₂ m ell M he.1 hM.le
  obtain ⟨Y, hY, _⟩ := (PhaseSpectrumParseval.proof f hf).2.2 1 ((N + 1 : ℕ) : ℤ) one_pos
  let B := (2 * Real.pi) * ‖Y‖ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C₂ * ((1 + C₁) * B), κ * γ, by positivity, mul_pos hκ hγ, ?_⟩
  intro R j s hs
  let T := modeBall d R
  let S := activeModes R n
  let o := ballOps L R S n
  let z := ballState L R n x
  let u := fun j t => arrayExtend S _ (z t).1 j
  let h := fun j t => arrayExtend S _ (z t).2 j
  let w := fun j t => arrayExtend T _ (o.slope (z t)) j
  let e := fun j t => arrayExtend T _ (o.gradient (z t)) j
  let q := fun j t => arrayExtend T _ (o.flux (z t)) j
  have hmodal : Modal n T u h w e q :=
    state_modal L R n (by positivity : 0 < ell / 2) hac hn (arrayRestrict S _ x)
  have hq : ∀ t, ∀ j ∈ T,
      q j t = L (arrayExtend T _ (WithLp.toLp 2 fun i : T => e i.1 t)) j := by
    intro t j hj
    have hE : (WithLp.toLp 2 fun i : T => e i.1 t) = o.gradient (z t) :=
      PiLp.ext fun i => extend_of_mem _ _ i.2
    rw [hE, show q j t = o.flux (z t) (⟨j, hj⟩ : T) from extend_of_mem _ _ hj]
    exact coeffB_apply L T (o.gradient (z t)) ⟨j, hj⟩
  have h0 (j : PhaseMode d) : ‖u j 0‖ ≤ ‖x j‖ := by
    have hz : (z 0).1 = arrayRestrict S _ x := by simp [z, ballState, S]
    change ‖arrayExtend S _ (z 0).1 j‖ ≤ ‖x j‖
    rw [hz]
    by_cases hj : j ∈ S
    · rw [extend_of_mem _ _ hj, BallLimit.restrict_apply]
    · rw [extend_of_notMem _ _ hj, norm_zero]
      exact norm_nonneg _
  let U := ∑ i ∈ T, (phaseWeight 1 (N : ℤ) i) ^ 2 * (‖freq n i‖ * ‖u i 0‖ ^ 2)
  let H := ∑ i ∈ T, (phaseWeight 1 (N : ℤ) i) ^ 2 * (‖h i 0‖ ^ 2 / ‖freq n i‖)
  have hU : U ≤ B := by
    calc
      U ≤ ∑ i ∈ T, (2 * Real.pi) * ‖Y i‖ ^ 2 := by
        unfold U
        apply Finset.sum_le_sum
        intro i _
        have hYi : ‖Y i‖ = wt i ^ (N + 1) * ‖x i‖ := by
          rw [hY i, ← hx, phaseWeight_one, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hw : wt i ≤ wt i ^ 2 := by nlinarith [wt_one_le i]
        have hi : ‖freq n i‖ * ‖u i 0‖ ^ 2 ≤
            (2 * Real.pi * wt i ^ 2) * ‖x i‖ ^ 2 :=
          mul_le_mul ((freq_le n hn i).trans (mul_le_mul_of_nonneg_left hw (by positivity)))
            (pow_le_pow_left₀ (norm_nonneg _) (h0 i) 2) (sq_nonneg _) (by positivity)
        rw [phaseWeight_one, hYi, pow_succ]
        exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (by ring)
      _ ≤ B := by
        change ∑ i ∈ T, (2 * Real.pi) * ‖Y i‖ ^ 2 ≤ (2 * Real.pi) * ‖Y‖ ^ 2
        have heq := Finset.mul_sum (s := T) (a := 2 * Real.pi) (f := fun i => ‖Y i‖ ^ 2)
        rw [← heq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hnorm : ‖Y‖ ^ 2 = ∑' i, ‖Y i‖ ^ 2 := by
          simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) Y
        rw [hnorm]
        have hsum : Summable (fun i => ‖Y i‖ ^ 2) := by
          simpa [Real.rpow_two] using (lp.memℓp Y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        exact hsum.sum_le_tsum T (fun _ _ => by positivity)
  have hH : H ≤ C₁ * U := (h₁ A L hA he
    (fun j hj => hbd j (hj.trans ((le_max_right r₀ r₁).trans (le_max_left _ _)))) hL n R hn
    u h w e q hmodal hq).1
  have hsum := h₂ A L hA he (fun j hj => hbd j (hj.trans (le_max_right _ _))) hL n R γ hn hγ
    (fun i _ hi => phase_gap hk hi) u h w e q hmodal hq s hs
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [← mul_add] at hsum
  by_cases hj : j ∈ T
  · obtain ⟨b, a, ha, hdec⟩ := hmodal.decay
    have heI (i : PhaseMode d) (hi : i ∈ T) : IntegrableOn (fun t => ‖e i t‖ ^ 2) (Ioi s) :=
      (sq_integrable (hmodal.cont_e i hi) ha (fun t ht => (hdec i hi t ht).2.2.1)).mono_set
        (Ioi_subset_Ioi hs)
    have hpart : (phaseWeight 1 (N : ℤ) j) ^ 2 * (∫ t in Ioi s, ‖e j t‖ ^ 2) ≤
        ∫ t in Ioi s, ∑ i ∈ T, (phaseWeight 1 (N : ℤ) i) ^ 2 * ‖e i t‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono ((heI j hj).const_mul _)
        (integrable_finsetSum T (fun i hi => (heI i hi).const_mul _))
        (fun t => Finset.single_le_sum (f := fun i => (phaseWeight 1 (N : ℤ) i) ^ 2 * ‖e i t‖ ^ 2)
          (fun i _ => by positivity) hj)
    have hb : U + H ≤ (1 + C₁) * B := by
      linarith [mul_le_mul_of_nonneg_left hU hC₁]
    have hh := hpart.trans (hsum.trans
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C₂ * Real.exp (-(κ * γ * s)))))
    rw [phaseWeight_one] at hh
    change (∫ t in Ioi s, ‖e j t‖ ^ 2) ≤ _
    rw [show C₂ * ((1 + C₁) * B) * ((1 + ‖lattice j‖) ^ N)⁻¹ ^ 2 * Real.exp (-(κ * γ * s)) =
        C₂ * Real.exp (-(κ * γ * s)) * ((1 + C₁) * B) / (wt j ^ N) ^ 2 by
          rw [div_eq_mul_inv, inv_pow]; ring]
    exact (le_div_iff₀ (sq_pos_of_pos (pow_pos (wt_pos j) N))).2 (by simpa [mul_comm] using hh)
  · have hz (t : ℝ) : ballDirichletGradient L R n x t j = 0 := extend_of_notMem _ _ hj
    calc
      (∫ t in Ioi s, ‖ballDirichletGradient L R n x t j‖ ^ 2) = 0 := by
        simp only [hz, norm_zero, zero_pow two_ne_zero, integral_zero]
      _ ≤ _ := by positivity

end BoundaryLayers.RationalLimit
