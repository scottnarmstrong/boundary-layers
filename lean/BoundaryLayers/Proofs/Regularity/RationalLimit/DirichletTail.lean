/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Dirichlet
import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletCompare
import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletEnergy
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Regularity.RationalLimit.Integrability
import BoundaryLayers.Proofs.Regularity.RationalLimit.Synthesis
import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.WeightFacts
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Regularity.BallExact.Arrays

/-! The limit of the Dirichlet layers at a rational normal. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallLimit

variable {d m : ℕ}

private theorem finite_tail_slope
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (hn : ‖n‖ = 1)
    (x : PhaseSeq d (PhaseVec (Fin m))) {ell : ℝ} (hell : 0 < ell)
    (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (t : ℝ) (k : PhaseMode d) :
    arrayExtend (modeBall d R) (PhaseVec (Fin m))
      ((ballOps L R (activeModes R n) n).slope (ballState L R n x t)) k =
    -phaseContractCLM n (ballDirichletGradient L R n x t k) := by
  let z := ballState L R n x
  let o := ballOps L R (activeModes R n) n
  let W := arrayExtend (modeBall d R) _ (o.slope (z t)) k
  change W = _
  have hm := state_modal L R n hell hac hn (arrayRestrict _ _ x)
  by_cases hk : k ∈ modeBall d R
  · have he := hm.grad k hk t
    change ballDirichletGradient L R n x t k =
      Complex.I • phaseNormal (freq n k) (arrayExtend _ _ (z t).1 k) - phaseNormal n W at he
    have hp : inner ℝ n (freq n k) = 0 := by
      change inner ℝ n (project n (phaseFreq k)) = 0
      rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    rw [he, map_sub, map_smul, phaseContractCLM_apply, phaseContractCLM_apply,
      BallExact.contract_normal, BallExact.contract_normal, hp, real_inner_self_eq_norm_sq, hn]
    simp
  · have hw : W = 0 := extend_of_notMem _ _ hk
    have he : ballDirichletGradient L R n x t k = 0 := extend_of_notMem _ _ hk
    rw [hw, he, map_zero, neg_zero]

private theorem mode_rapid (f : Field d m) (hf : TorusSmooth f) (N : ℕ) :
    ∃ C ≥ 0, ∀ k, ‖phaseSlice f k‖ ≤ C * (wt k ^ N)⁻¹ := by
  obtain ⟨Y, hY, _⟩ := (PhaseSpectrumParseval.proof f hf).2.2 1 (N : ℤ) one_pos
  refine ⟨‖Y‖, norm_nonneg _, fun k => ?_⟩
  have h := lp.norm_apply_le_norm two_ne_zero Y k
  rw [hY k, phaseWeight_one, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (wt_pos k) N)).2 (by simpa only [mul_comm] using h)

private theorem tail_data
    {A : Coeff d m} (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {f : Field d m} (hf : TorusSmooth f)
    {v : LiftFunction d m} (hv : DirichletLift A (direction k) f v)
    (x : PhaseSeq d (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j) :
    let n := direction k
    let c := fun j => phaseSlice f j -
      phaseContractCLM n (∫ t in Ioi (0 : ℝ), phaseRotation n j t • phaseE n v t j)
    (∀ j, Tendsto (fun t => phaseSlice (fun θ => v (θ,t)) j) atTop (𝓝 (c j))) ∧
    (∀ j, Tendsto (fun R : ℕ => ballTail L R n x j) atTop (𝓝 (c j))) ∧
    ∀ N : ℕ, ∃ C ≥ 0,
      (∀ t ≥ 0, ∀ j, ‖phaseSlice (fun θ => v (θ,t)) j‖ ≤ C * (wt j ^ N)⁻¹) ∧
      (∀ (R : ℕ) j, ‖ballTail L R n x j‖ ≤ C * (wt j ^ N)⁻¹) := by
  intro n c
  have hn : ‖n‖ = 1 := direction_norm hk
  obtain ⟨r, hop⟩ := operator_zero d
  obtain ⟨M, hM, hbd⟩ := RateCoefficientFinite.proof A r hA
  obtain ⟨_, _, hop⟩ := hop m ell M he.1 hM.le
  obtain ⟨_, hac⟩ := hop A L hA he hbd hL
  have hell : 0 < ell / 2 := by have := he.1; positivity
  have hmain (N : ℕ) : ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ j,
      let F := fun t => phaseRotation n j t • phaseE n v t j
      let G := fun R t => phaseRotation n j t • ballDirichletGradient L R n x t j
      IntegrableOn F (Ioi 0) ∧ (∀ R, IntegrableOn (G R) (Ioi 0)) ∧
      (∫ t in Ioi 0, ‖F t‖) ≤ B * (wt j ^ N)⁻¹ ∧
      (∀ R, (∫ t in Ioi 0, ‖G R t‖) ≤ B * (wt j ^ N)⁻¹) ∧
      Tendsto (fun R => ∫ t in Ioi 0, G R t) atTop (𝓝 (∫ t in Ioi 0, F t)) := by
    obtain ⟨C, κ, hC, hκ, hB⟩ := dirichlet_mode_energy L hA he hL hk f hf x hx N
    let B := Real.sqrt (2 * C) / (1 - Real.exp (-(κ / 2)))
    have hden : 0 < 1 - Real.exp (-(κ / 2)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    refine ⟨B, κ, by dsimp [B]; positivity, hκ, fun j => ?_⟩
    intro F G
    let w := (wt j ^ N)⁻¹
    have hw : 0 ≤ w := by dsimp [w]; positivity
    obtain ⟨hF, hG, hconv⟩ := dirichlet_mode_compare L hell hac hA hL hn hv x hx j
    have hρ := (continuous_phaseRotation n j).aestronglyMeasurable
      (μ := volume.restrict (Ioi (0 : ℝ)))
    have hfL : MemLp F 2 (volume.restrict (Ioi 0)) :=
      hF.norm.mono' (hρ.smul hF.aestronglyMeasurable)
        (Eventually.of_forall fun t => by simp [F, norm_smul, norm_phaseRotation])
    have hgL (R : ℕ) : MemLp (G R) 2 (volume.restrict (Ioi 0)) :=
      (hG R).norm.mono' (hρ.smul (hG R).aestronglyMeasurable)
        (Eventually.of_forall fun t => by simp [G, norm_smul, norm_phaseRotation])
    have hor (R : ℕ) (s : ℝ) (hs : 0 ≤ s) :
        (∫ t in Ioi s, ‖G R t‖ ^ 2) ≤ (C * w ^ 2) * Real.exp (-(κ * s)) := by
      simpa only [G, norm_smul, norm_phaseRotation, one_mul] using hB R j s hs
    have hdiff : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖G R t - F t‖ ^ 2) atTop (𝓝 0) := by
      simpa only [G, F, ← smul_sub, norm_smul, norm_phaseRotation, one_mul] using hconv
    obtain ⟨hfi, hfb, hlim⟩ := tendsto_integral_depth hfL hgL (by positivity : 0 ≤ C * w ^ 2)
      hκ hor hdiff
    have hsq : Real.sqrt (2 * (C * w ^ 2)) = Real.sqrt (2 * C) * w := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hw]
    rw [hsq] at hfb
    have hfb' : (∫ t in Ioi 0, ‖F t‖) ≤ B * w := by
      dsimp [B]
      rw [div_mul_eq_mul_div]
      exact hfb
    refine ⟨hfi, fun R => (integrable_depth_tail (hgL R) (by positivity) hκ (hor R) 0 le_rfl).1,
      hfb', fun R => ?_, hlim⟩
    have h := (integrable_depth_tail (hgL R) (show 0 ≤ C * w ^ 2 by positivity) hκ (hor R) 0 le_rfl).2
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h
    refine h.trans ?_
    rw [Real.sqrt_mul hC, Real.sqrt_sq hw]
    change Real.sqrt C * w / (1 - Real.exp (-(κ / 2))) ≤
      (Real.sqrt (2 * C) / (1 - Real.exp (-(κ / 2)))) * w
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hw) hden.le
  have hTail (R : ℕ) (j : PhaseMode d) :
      ballTail L R n x j = phaseSlice f j -
        phaseContractCLM n (∫ t in Ioi 0, phaseRotation n j t • ballDirichletGradient L R n x t j) := by
    obtain ⟨_, _, _, _, hh⟩ := hmain 0
    have hi := (hh j).2.1 R
    rw [ballTail, hx, sub_eq_add_neg]
    congr 1
    rw [← (phaseContractCLM n).integral_comp_comm hi, ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [finite_tail_slope L R n hn x hell hac, map_smul, smul_neg, phaseRotation]
  refine ⟨fun j => ?_, fun j => ?_, fun N => ?_⟩
  · obtain ⟨_, _, _, _, hh⟩ := hmain 0
    have hi := (hh j).1
    have h := (exact_mode_integral hv hn j hi).2
    change Tendsto (fun t => phaseSlice (fun θ => v (θ,t)) j) atTop
      (𝓝 (phaseSlice f j - phaseContractCLM n (∫ t in Ioi 0, phaseRotation n j t • phaseE n v t j)))
    have hI : (∫ t in Ioi (0 : ℝ), -phaseContractCLM n (phaseRotation n j t • phaseE n v t j)) =
        -phaseContractCLM n (∫ t in Ioi 0, phaseRotation n j t • phaseE n v t j) := by
      rw [← (phaseContractCLM n).integral_comp_comm hi, integral_neg]
    dsimp only at h
    rwa [hI, ← sub_eq_add_neg] at h
  · obtain ⟨_, _, _, _, hh⟩ := hmain 0
    have h := ((phaseContractCLM n).continuous.tendsto _).comp (hh j).2.2.2.2
    exact (h.const_sub (phaseSlice f j)).congr (fun R => (hTail R j).symm)
  · obtain ⟨B, _, hB, _, hh⟩ := hmain N
    obtain ⟨D, hD, hF⟩ := mode_rapid f hf N
    let K := ‖phaseContractCLM (m := m) n‖
    refine ⟨D + K * B, by positivity, ?_, ?_⟩
    · intro t ht j
      have hi := (hh j).1
      have qI : IntegrableOn (fun s => -phaseContractCLM n (phaseRotation n j s • phaseE n v s j))
          (Ioi 0) := ((phaseContractCLM n).integrable_comp hi).neg
      have hfbd := (hh j).2.2.1
      have hI := (exact_mode_integral hv hn j hi).1 t ht
      dsimp only at hI
      rw [hI]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      apply add_le_add (hF j)
      rw [intervalIntegral.integral_of_le ht]
      calc
        _ ≤ ∫ s in Ioc 0 t, ‖-phaseContractCLM n (phaseRotation n j s • phaseE n v s j)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioi 0, ‖-phaseContractCLM n (phaseRotation n j s • phaseE n v s j)‖ :=
          setIntegral_mono_set qI.norm (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.of_forall fun _ hs => Ioc_subset_Ioi_self hs)
        _ ≤ K * (∫ s in Ioi 0, ‖phaseRotation n j s • phaseE n v s j‖) := by
          rw [← integral_const_mul]
          exact integral_mono qI.norm (hi.norm.const_mul K) fun s => by
            rw [norm_neg]
            exact (phaseContractCLM n).le_opNorm _
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfbd (norm_nonneg _)
    · intro R j
      rw [hTail R j, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add (hF j) ?_)
      have hG := (hh j).2.2.2.1 R
      refine ((phaseContractCLM n).le_opNorm _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hG) (norm_nonneg _)

/-- The exact tail, its parallel support, and convergence of the finite Dirichlet tails. -/
public theorem dirichlet_limit {D m : ℕ} (hD : 1 ≤ D) {ell : ℝ} {A : Coeff (D + 1) m}
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    (f : Field (D + 1) m) (hf : TorusSmooth f)
    (x : PhaseSeq (D + 1) (PhaseVec (Fin m))) (hx : ∀ j, x j = phaseSlice f j) :
    ∃ (v : LiftFunction (D + 1) m) (φ : Field (D + 1) m),
      DirichletLift A (direction k) f v ∧ TorusSmooth φ ∧
      (∀ θ, Tendsto (fun t => v (θ,t)) atTop (𝓝 (φ θ))) ∧
      (∀ θ θ', inner ℝ (direction k) θ = inner ℝ (direction k) θ' → φ θ = φ θ') ∧
      (∀ j, Tendsto (fun R : ℕ => ballTail L R (direction k) x j) atTop (𝓝 (phaseSlice φ j))) ∧
      ∀ N : ℕ, ∃ C, ∀ (R : ℕ) (j : PhaseMode (D + 1)),
        ‖ballTail L R (direction k) x j‖ ≤ C * ((1 + ‖lattice j‖) ^ N)⁻¹ := by
  let n := direction k
  have hn : ‖n‖ = 1 := direction_norm hk.1
  obtain ⟨v, hv⟩ := dirichlet_exists (by omega : 2 ≤ D + 1) hA he hn hf
  let c := fun j => phaseSlice f j -
    phaseContractCLM n (∫ t in Ioi (0 : ℝ), phaseRotation n j t • phaseE n v t j)
  obtain ⟨hl, hR, hbound⟩ := tail_data L hA he hL hk.1 hf hv x hx
  have hfree (j : PhaseMode (D + 1)) (hj : project n (phaseFreq j) ≠ 0) : c j = 0 := by
    obtain ⟨r, hop⟩ := operator_zero (D + 1)
    obtain ⟨M, hM, hbd⟩ := RateCoefficientFinite.proof A r hA
    obtain ⟨_, _, hop⟩ := hop m ell M he.1 hM.le
    obtain ⟨_, hac⟩ := hop A L hA he hbd hL
    have hell : 0 < ell / 2 := by have := he.1; positivity
    have h0 : Tendsto (fun R : ℕ => ballTail L R n x j) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [BallExact.eventually_ball j] with R hRj
      exact (tail_active L R n hell hac hn x (BallLimit.mem_active.mpr ⟨hRj, hj⟩)).symm
    exact tendsto_nhds_unique (hR j) h0
  obtain ⟨b, hb, _⟩ := PhaseWeightFacts.proof (D + 1)
  have hbs : Summable (fun j : PhaseMode (D + 1) => (wt j ^ b)⁻¹) := by
    simpa [phaseWeight, zpow_neg, zpow_natCast] using hb
  have hsum (r : ℕ) : Summable (fun j : PhaseMode (D + 1) => cellWeight j ^ r * ‖c j‖) := by
    obtain ⟨C, hC, hB, _⟩ := hbound (r + b)
    refine (hbs.mul_left C).of_nonneg_of_le (fun j => by unfold cellWeight; positivity) (fun j => ?_)
    have hlim : ‖c j‖ ≤ C * (wt j ^ (r + b))⁻¹ :=
      le_of_tendsto (hl j).norm ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hB t ht j)
    change wt j ^ r * ‖c j‖ ≤ _
    calc
      _ ≤ wt j ^ r * (C * (wt j ^ (r + b))⁻¹) :=
        mul_le_mul_of_nonneg_left hlim (by positivity)
      _ = _ := by rw [pow_add, mul_inv]; field_simp [ne_of_gt (wt_pos j)]
  have hdom : ∃ B : PhaseMode (D + 1) → ℝ, Summable B ∧
      ∀ t ≥ 0, ∀ j, ‖phaseSlice (fun θ => v (θ,t)) j‖ ≤ B j := by
    obtain ⟨C, _, hC, _⟩ := hbound b
    exact ⟨fun j => C * (wt j ^ b)⁻¹, hbs.mul_left C, hC⟩
  obtain ⟨φ, hφ, ht, hpar, hcoeff⟩ := synthesize_tail n v c
    (fun t ht => TailAux.sliceSmooth hv.1.1 hv.1.2.1 ht) hl hfree hsum hdom
  refine ⟨v, φ, hv, hφ, ht, hpar, fun j => ?_, fun N => ?_⟩
  · rw [hcoeff]
    exact hR j
  · obtain ⟨C, _, _, hC⟩ := hbound N
    exact ⟨C, hC⟩

end BoundaryLayers.RationalLimit
