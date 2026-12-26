/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Weights
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Modal Green identity in moving phase, SZ17 L570–585 and L1218–1230,
SZ16 L120–126. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace BoundaryLayers

variable {d m : ℕ}

private theorem innerNormal (n : Point d) (q : PhaseGrad d m) (w : PhaseVec (Fin m)) :
    inner ℂ q (phaseNormal n w) = inner ℂ (phaseContract n q) w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, phaseNormal, phaseContract, WithLp.ofLp_toLp, Pi.star_apply,
    star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem innerIntegrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f g : ℝ → E} {μ : Measure ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => inner ℂ (f t) (g t)) μ :=
  (integrable_congr (show (fun t => inner ℂ ((hf.toLp f) t) ((hg.toLp g) t)) =ᵐ[μ]
      (fun t => inner ℂ (f t) (g t)) from by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht ht'
    rw [ht, ht'])).mp (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g))

private theorem nearDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : SmoothNear (Ici (0 : ℝ)) f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt f (deriv f t) t := by
  obtain ⟨U, ho, hs, h⟩ := hf
  exact ((h.contDiffAt (ho.mem_nhds (hs ht))).differentiableAt (by simp)).hasDerivAt

public theorem PhaseModalGreen.proof : PhaseModalGreen.Stmt := by
  intro d m A n v hA hn hv he k w hw hwmem D hD
  obtain ⟨_, hQ, _, hdiv, hbottom, _⟩ := PhaseMovingCalculus.proof A n v hA hn.1 hv he k
  let Q := fun t => phaseQ A n v t k
  let N := fun t => phaseContract n (Q t)
  have hQmem := phaseQ_memLp hA n hv k
  have hNmem : MemLp N 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have h := (phaseContractCLM n).comp_memLp' hQmem
    simpa only [Function.comp_def, phaseContractCLM_apply] using h
  let G := fun t => inner ℂ (Q t) (D t)
  have hG : Integrable G (volume.restrict (Ioi (0 : ℝ))) := innerIntegrable hQmem hD
  refine ⟨hG, ?_⟩
  change (∫ t in Ioi (0 : ℝ), G t) = inner ℂ (phaseSlice (traceFlux A n v) k) (w 0)
  rw [← hbottom]
  change (∫ t in Ioi (0 : ℝ), G t) = inner ℂ (N 0) (w 0)
  by_cases hk : k = 0
  · subst k
    have hz := phaseContract_zeroMode hA n hv he
    have hzero (t : ℝ) (ht : 0 ≤ t) : G t = 0 := by
      have hnormal : phaseNormal (0 : Point d) (w t) = 0 := by
        apply PiLp.ext
        intro a
        simp [phaseNormal]
      simp only [G, Q, D, phaseFreq_zero, hnormal, smul_zero, zero_sub, inner_neg_right,
        innerNormal, hz t ht, inner_zero_left, neg_zero]
    have hi : G =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact hzero t ht.le
    rw [integral_congr_ae hi, integral_zero, show N 0 = 0 from hz 0 le_rfl, inner_zero_left]
  · let B := fun t => inner ℂ (N t) (w t)
    have hB : Integrable B (volume.restrict (Ioi (0 : ℝ))) := innerIntegrable hNmem (hwmem hk)
    have hnDeriv (t : ℝ) (ht : 0 ≤ t) :
        HasDerivAt N (phaseContract n (deriv Q t)) t := by
      have hh := ((phaseContractCLM n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        (f := Q) (nearDeriv hQ ht)
      change HasDerivAt (fun s => phaseContractCLM n (Q s)) (phaseContractCLM n (deriv Q t)) t at hh
      simpa only [phaseContractCLM_apply, N] using hh
    have hBderiv (t : ℝ) (ht : 0 < t) : HasDerivAt B (-G t) t := by
      have hh := (hnDeriv t ht.le).inner ℂ (nearDeriv hw ht.le)
      change HasDerivAt B (inner ℂ (N t) (deriv w t) +
        inner ℂ (phaseContract n (deriv Q t)) (w t)) t at hh
      have hdiv' : Complex.I • phaseContract (phaseFreq k) (Q t) = phaseContract n (deriv Q t) :=
        hdiv t ht
      convert hh using 1
      rw [← hdiv', inner_smul_left, Complex.conj_I]
      change -(inner ℂ (Q t) (Complex.I • phaseNormal (phaseFreq k) (w t) -
        phaseNormal n (deriv w t))) = _
      rw [inner_sub_right, inner_smul_right, innerNormal, innerNormal]
      change -(Complex.I * inner ℂ (phaseContract (phaseFreq k) (Q t)) (w t) -
        inner ℂ (N t) (deriv w t)) = _
      ring
    have hneg : IntegrableOn (fun t => -G t) (Ioi (0 : ℝ)) := hG.neg
    have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hBderiv hneg hB
    -- Use the sequence of integer top depths, along which the pairing tends to zero.
    have htop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hInt := intervalIntegral_tendsto_integral_Ioi 0 hneg htop
    have hPair := (hlim.comp htop).sub_const (B 0)
    have hEq (j : ℕ) : (∫ t in (0 : ℝ)..(j : ℝ), -G t) = B j - B 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Nat.cast_nonneg j)
      · intro t ht
        exact ((hnDeriv t ht.1).inner ℂ (nearDeriv hw ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact hBderiv t ht.1
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg j)]
        exact hneg.mono_set Ioc_subset_Ioi_self
    have hEqInt := tendsto_nhds_unique hInt (hPair.congr (fun j => (hEq j).symm))
    change (∫ t in Ioi (0 : ℝ), -G t) = 0 - B 0 at hEqInt
    rw [integral_neg, zero_sub, neg_inj] at hEqInt
    exact hEqInt

end BoundaryLayers
