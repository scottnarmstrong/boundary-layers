/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannCompare
import BoundaryLayers.Proofs.Regularity.RationalLimit.WeightedFlux
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Regularity.BallExact.Arrays

/-! Uniform finite Neumann flux bounds. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallLimit

variable {d m : ℕ}

public theorem tangent_weighted (n : Point d) {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) (σ : ℤ) :
    ∃ Y : PhaseSeq d (PhaseGrad d m), PhaseRep 1 σ (tangentArray n w) Y := by
  have h (i j : Fin d) : ∃ x : PhaseSeq d (PhaseGrad d m),
      ∀ q, x q = phaseWeight 1 σ q • phaseNormal (tangent n i j) (phaseSlice (w i j) q) := by
    obtain ⟨y, hy, _⟩ := (PhaseSpectrumParseval.proof (w i j) (hw i j)).2.2 1 σ one_pos
    refine ⟨⟨fun q => phaseNormal (tangent n i j) (y q), memℓp_gen ?_⟩, fun q => ?_⟩
    · have hs := ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp y)).mul_left
        (‖tangent n i j‖ ^ (2 : ℝ≥0∞).toReal)
      exact hs.congr fun q => by rw [norm_phaseNormal, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    · change normalMap (tangent n i j) (y q) = _
      rw [hy q, ContinuousLinearMap.map_smul_of_tower]
      rfl
  choose x hx using h
  refine ⟨∑ i, ∑ j, x i j, fun q => ?_⟩
  simp only [lp.coeFn_sum, Finset.sum_apply, tangentArray, hx, Finset.smul_sum]

private theorem flux_face_bound
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m)) (j : modeBall d R) :
    ‖arrayExtend (activeModes R n) _ (ballFluxState L R n x 0).2 j.1‖ ≤
      ‖freq n j.1‖ * ‖x j.1‖ := by
  let o := ballOps L R (activeModes R n) n
  have hz : (ballFluxState L R n x 0).2 = -o.tangent.adjoint (arrayRestrict _ _ x) := by
    simp [ballFluxState, o]
  rw [hz]
  by_cases hj : j.1 ∈ activeModes R n
  · rw [extend_of_mem _ _ hj, PiLp.neg_apply, norm_neg,
      BallExact.tangent_adjoint_at L (BallExact.active_subset R n), norm_smul, norm_neg,
      Complex.norm_I, one_mul, BallExact.restrict_at]
    exact norm_phaseContract_le _ _
  · rw [extend_of_notMem _ _ hj, norm_zero]
    positivity

private theorem weighted_mode_integral {n : Point d} {T : Finset (PhaseMode d)}
    {u h a : PhaseMode d → ℝ → PhaseVec (Fin m)} {e q : PhaseMode d → ℝ → PhaseGrad d m}
    {σ : ℤ} {C s : ℝ} {j : PhaseMode d}
    (hmodal : Modal n T u h a e q)
    (hQ : ∀ t, (∑ i ∈ T, (phaseWeight 1 σ i) ^ 2 * ‖q i t‖ ^ 2) ≤
      C * ∑ i ∈ T, (phaseWeight 1 σ i) ^ 2 * ‖e i t‖ ^ 2) (hj : j ∈ T) (hs : 0 ≤ s) :
    (phaseWeight 1 σ j) ^ 2 * (∫ t in Ioi s, ‖q j t‖ ^ 2) ≤
      C * ∫ t in Ioi s, ∑ i ∈ T, (phaseWeight 1 σ i) ^ 2 * ‖e i t‖ ^ 2 := by
  obtain ⟨b, rate, hr, hdec⟩ := hmodal.decay
  have heI (i : PhaseMode d) (hi : i ∈ T) : IntegrableOn (fun t => ‖e i t‖ ^ 2) (Ioi s) :=
    (sq_integrable (hmodal.cont_e i hi) hr (fun t ht => (hdec i hi t ht).2.2.1)).mono_set
      (Ioi_subset_Ioi hs)
  have hqI : IntegrableOn (fun t => ‖q j t‖ ^ 2) (Ioi s) :=
    (sq_integrable (hmodal.cont_q j hj) hr (fun t ht => (hdec j hj t ht).2.2.2)).mono_set
      (Ioi_subset_Ioi hs)
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono (hqI.const_mul _)
    ((integrable_finsetSum T (fun i hi => (heI i hi).const_mul _)).const_mul C)
    (fun t => (Finset.single_le_sum (f := fun i => (phaseWeight 1 σ i) ^ 2 * ‖q i t‖ ^ 2)
      (fun i _ => by positivity) hj).trans (hQ t))

private theorem modal_of_trajectory
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) {ell : ℝ} (hell : 0 < ell)
    (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (u : ModeArray (activeModes R n) (PhaseVec (Fin m)))
    (z : ℝ → ModeArray (activeModes R n) (PhaseVec (Fin m)) ×
      ModeArray (activeModes R n) (PhaseVec (Fin m))) :
    let o := ballOps L R (activeModes R n) n
    z = (fun t : ℝ => NormedSpace.exp ((t : ℂ) • o.generator) (u, forwardGraph o.generator u)) →
    Modal n (modeBall d R)
      (fun j t => arrayExtend (activeModes R n) _ (z t).1 j)
      (fun j t => arrayExtend (activeModes R n) _ (z t).2 j)
      (fun j t => arrayExtend (modeBall d R) _ (o.slope (z t)) j)
      (fun j t => arrayExtend (modeBall d R) _ (o.gradient (z t)) j)
      (fun j t => arrayExtend (modeBall d R) _ (o.flux (z t)) j) := by
  intro o hz
  subst z
  simpa only [o] using state_modal L R n hell hac hn u

public theorem neumann_mode_energy {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) w j) (N : ℕ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (R : ℕ) (j : PhaseMode d) (s : ℝ), 0 ≤ s →
      (∫ t in Ioi s, ‖ballNeumannFlux L R (direction k) x t j‖ ^ 2) ≤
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
  obtain ⟨r₃, h₃⟩ := weighted_flux d (N : ℤ)
  obtain ⟨M, hM, hbd⟩ := RateCoefficientFinite.proof A (max (max r₀ r₁) (max r₂ r₃)) hA
  obtain ⟨K, _, h₀⟩ := h₀ m ell M hell hM.le
  obtain ⟨_, hac⟩ := h₀ A L hA he
    (fun j hj => hbd j (hj.trans ((le_max_left r₀ r₁).trans (le_max_left _ _)))) hL
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ m ell M hell hM.le
  obtain ⟨C₂, κ, hC₂, hκ, h₂⟩ := h₂ m ell M hell hM.le
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ m ell M hell hM.le
  obtain ⟨Y, hY⟩ := tangent_weighted n hw ((N + 1 : ℕ) : ℤ)
  let B := 2 * Real.pi * ‖Y‖ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C₃ * (C₂ * ((1 + C₁) * B)), κ * γ, by positivity, mul_pos hκ hγ, ?_⟩
  intro R j s hs
  let T := modeBall d R
  let S := activeModes R n
  let o := ballOps L R S n
  let z := ballFluxState L R n x
  let u := fun j t => arrayExtend S _ (z t).1 j
  let h := fun j t => arrayExtend S _ (z t).2 j
  let a := fun j t => arrayExtend T _ (o.slope (z t)) j
  let e := fun j t => arrayExtend T _ (o.gradient (z t)) j
  let q := fun j t => arrayExtend T _ (o.flux (z t)) j
  let u₀ := (forwardGraph o.generator).inverse (-o.tangent.adjoint (arrayRestrict _ _ x))
  have hz : z = ballState L R n (arrayExtend S _ u₀) :=
    neumann_state_as_dirichlet L R n x (by positivity : 0 < ell / 2) hac hn
  let z₀ := fun t : ℝ => NormedSpace.exp ((t : ℂ) • o.generator) (u₀, forwardGraph o.generator u₀)
  have hze : z = z₀ := by
    rw [hz]
    funext t
    unfold ballState
    rw [BallLimit.restrict_extend]
  have hmodal : Modal n T u h a e q :=
    modal_of_trajectory L R n (by positivity : 0 < ell / 2) hac hn u₀ z hze
  have hq : ∀ t, ∀ j ∈ T,
      q j t = L (arrayExtend T _ (WithLp.toLp 2 fun i : T => e i.1 t)) j := by
    intro t j hj
    have hE : (WithLp.toLp 2 fun i : T => e i.1 t) = o.gradient (z t) :=
      PiLp.ext fun i => extend_of_mem _ _ i.2
    rw [hE, show q j t = o.flux (z t) (⟨j, hj⟩ : T) from extend_of_mem _ _ hj]
    exact coeffB_apply L T (o.gradient (z t)) ⟨j, hj⟩
  let U := ∑ i ∈ T, (phaseWeight 1 (N : ℤ) i) ^ 2 * (‖freq n i‖ * ‖u i 0‖ ^ 2)
  let H := ∑ i ∈ T, (phaseWeight 1 (N : ℤ) i) ^ 2 * (‖h i 0‖ ^ 2 / ‖freq n i‖)
  have hH : H ≤ B := by
    calc
      H ≤ ∑ i ∈ T, (2 * Real.pi) * ‖Y i‖ ^ 2 := by
        unfold H
        apply Finset.sum_le_sum
        intro i hi
        have hYi : ‖Y i‖ = wt i ^ (N + 1) * ‖x i‖ := by
          rw [hY i, ← hx, phaseWeight_one, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hw := show wt i ≤ wt i ^ 2 by nlinarith [wt_one_le i]
        have hb := flux_face_bound L R n x (⟨i,hi⟩ : T)
        have hi' : ‖h i 0‖ ^ 2 / ‖freq n i‖ ≤ ‖freq n i‖ * ‖x i‖ ^ 2 := by
          by_cases hp : ‖freq n i‖ = 0
          · simp [hp]
          · apply (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))).2
            exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
        have hg : ‖freq n i‖ * ‖x i‖ ^ 2 ≤ (2 * Real.pi * wt i ^ 2) * ‖x i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ((freq_le n hn i).trans
            (mul_le_mul_of_nonneg_left hw (by positivity))) (sq_nonneg _)
        rw [phaseWeight_one, hYi, pow_succ]
        exact (mul_le_mul_of_nonneg_left (hi'.trans hg) (sq_nonneg _)).trans_eq (by ring)
      _ ≤ B := by
        change ∑ i ∈ T, (2 * Real.pi) * ‖Y i‖ ^ 2 ≤ (2 * Real.pi) * ‖Y‖ ^ 2
        rw [← Finset.mul_sum (s := T) (a := 2 * Real.pi) (f := fun i => ‖Y i‖ ^ 2)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hnorm : ‖Y‖ ^ 2 = ∑' i, ‖Y i‖ ^ 2 := by
          simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) Y
        rw [hnorm]
        have hsum : Summable (fun i => ‖Y i‖ ^ 2) := by
          simpa [Real.rpow_two] using (lp.memℓp Y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        exact hsum.sum_le_tsum T (fun _ _ => by positivity)
  have hU : U ≤ C₁ * H := (h₁ A L hA he
    (fun j hj => hbd j (hj.trans ((le_max_right r₀ r₁).trans (le_max_left _ _)))) hL n R hn
    u h a e q hmodal hq).2.1
  have hsum := h₂ A L hA he (fun j hj => hbd j (hj.trans ((le_max_left r₂ r₃).trans (le_max_right _ _))))
    hL n R γ hn hγ (fun i _ hi => phase_gap hk hi) u h a e q hmodal hq s hs
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [← mul_add] at hsum
  have hQ (t : ℝ) :
      (∑ i ∈ T, (phaseWeight 1 (N : ℤ) i) ^ 2 * ‖q i t‖ ^ 2) ≤
        C₃ * (∑ i ∈ T, (phaseWeight 1 (N : ℤ) i) ^ 2 * ‖e i t‖ ^ 2) := by
    have hh := h₃ A L hA he (fun j hj => hbd j (hj.trans ((le_max_right r₂ r₃).trans
      (le_max_right _ _)))) hL T (o.gradient (z t)) (o.flux (z t)) rfl
    rw [← Finset.sum_coe_sort T (fun i => (phaseWeight 1 (N : ℤ) i) ^ 2 * ‖q i t‖ ^ 2),
      ← Finset.sum_coe_sort T (fun i => (phaseWeight 1 (N : ℤ) i) ^ 2 * ‖e i t‖ ^ 2)]
    have he (i : T) : e i.1 t = o.gradient (z t) i := extend_of_mem _ _ i.2
    have hf (i : T) : q i.1 t = o.flux (z t) i := extend_of_mem _ _ i.2
    simp_rw [he, hf]
    exact hh
  by_cases hj : j ∈ T
  · have hpart := weighted_mode_integral hmodal hQ hj hs
    have hb : U + H ≤ (1 + C₁) * B := by
      linarith [mul_le_mul_of_nonneg_left hH hC₁]
    have hh := hpart.trans (mul_le_mul_of_nonneg_left (hsum.trans
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C₂ * Real.exp (-(κ * γ * s))))) hC₃.le)
    rw [phaseWeight_one] at hh
    have hqj : (∫ t in Ioi s, ‖ballNeumannFlux L R (direction k) x t j‖ ^ 2) =
        ∫ t in Ioi s, ‖q j t‖ ^ 2 := rfl
    rw [hqj]
    rw [show C₃ * (C₂ * ((1 + C₁) * B)) * ((1 + ‖lattice j‖) ^ N)⁻¹ ^ 2 *
        Real.exp (-(κ * γ * s)) =
        C₃ * (C₂ * Real.exp (-(κ * γ * s)) * ((1 + C₁) * B)) / (wt j ^ N) ^ 2 by
          rw [div_eq_mul_inv, inv_pow]; ring]
    exact (le_div_iff₀ (sq_pos_of_pos (pow_pos (wt_pos j) N))).2 (by simpa [mul_comm] using hh)
  · have hz (t : ℝ) : ballNeumannFlux L R n x t j = 0 := extend_of_notMem _ _ hj
    calc
      (∫ t in Ioi s, ‖ballNeumannFlux L R n x t j‖ ^ 2) = 0 := by
        simp only [hz, norm_zero, zero_pow two_ne_zero, integral_zero]
      _ ≤ _ := by positivity

end BoundaryLayers.RationalLimit
