/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.PairLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! Passing modewise depth pairings to the limit and exchanging their sum with integration. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

/-- Modewise convergence and a summable bound on the integrated norms give convergence to the
integral of the field represented by the limiting modes. -/
public theorem tendsto_mode_integrals {ι V : Type*} [Countable ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : ℕ → ι → ℝ → V} {b : ι → ℝ → V} {F : ℝ → V} {B : ι → ℝ}
    (hb : ∀ j, IntegrableOn (b j) (Ioi 0))
    (hB : Summable B)
    (haB : ∀ R j, ‖∫ t in Ioi (0 : ℝ), a R j t‖ ≤ B j)
    (hbB : ∀ j, (∫ t in Ioi (0 : ℝ), ‖b j t‖) ≤ B j)
    (hlim : ∀ j, Tendsto (fun R => ∫ t in Ioi (0 : ℝ), a R j t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), b j t)))
    (hF : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun j => b j t) (F t)) :
    Tendsto (fun R => ∑' j, ∫ t in Ioi (0 : ℝ), a R j t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), F t)) := by
  have hs : Summable (fun j => ∫ t in Ioi (0 : ℝ), ‖b j t‖) :=
    hB.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbB
  have he : (∑' j, ∫ t in Ioi (0 : ℝ), b j t) = ∫ t in Ioi (0 : ℝ), F t :=
    (hasSum_integral_of_summable_integral_norm hb hs).tsum_eq.trans
      (integral_congr_ae (hF.mono fun _ ht => ht.tsum_eq))
  rw [← he]
  exact tendsto_tsum_of_dominated_convergence hB hlim (Eventually.of_forall haB)

/-- For a bounded potential and an absolutely integrable flux, the modal majorant is the
product of the potential bound and the bound on the integral of the flux norm. -/
public theorem mode_inner_integral_bound {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {u q : ℝ → U} {M C : ℝ} (hM0 : 0 ≤ M)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖u t‖ ≤ M)
    (hq : IntegrableOn q (Ioi 0)) (hC : (∫ t in Ioi (0 : ℝ), ‖q t‖) ≤ C) :
    (∫ t in Ioi (0 : ℝ), ‖inner ℂ (u t) (q t)‖) ≤ M * C := by
  have hi := integrable_inner_of_bounded_left hu hM hq
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), M * ‖q t‖ := by
      refine integral_mono_ae hi.norm (hq.norm.const_mul M) ?_
      filter_upwards [hM] with t ht
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    _ ≤ M * C := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hC hM0

/-- Summation of the uniformly convergent potential part against an absolutely integrable flux. -/
public theorem tendsto_mode_inner_integrals {ι U : Type*} [Countable ι]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {u q : ι → ℝ → U} {uR qR : ℕ → ι → ℝ → U} {F : ℝ → ℂ}
    {M C : ι → ℝ} (hM0 : ∀ j, 0 ≤ M j) (hB : Summable (fun j => M j * C j))
    (hu : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Ioi (0 : ℝ))))
    (huR : ∀ R j, AEStronglyMeasurable (uR R j) (volume.restrict (Ioi (0 : ℝ))))
    (hq : ∀ j, IntegrableOn (q j) (Ioi 0)) (hqR : ∀ R j, IntegrableOn (qR R j) (Ioi 0))
    (hM : ∀ j, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖u j t‖ ≤ M j)
    (hMR : ∀ R j, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖uR R j t‖ ≤ M j)
    (hC : ∀ j, (∫ t in Ioi (0 : ℝ), ‖q j t‖) ≤ C j)
    (hCR : ∀ R j, (∫ t in Ioi (0 : ℝ), ‖qR R j t‖) ≤ C j)
    {e : ℕ → ι → ℝ} (he : ∀ j, Tendsto (fun R => e R j) atTop (𝓝 0))
    (hE : ∀ j, ∀ᶠ R in atTop, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖uR R j t - u j t‖ ≤ e R j)
    (hL : ∀ j, Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖qR R j t - q j t‖) atTop (𝓝 0))
    (hF : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun j => inner ℂ (u j t) (q j t)) (F t)) :
    Tendsto (fun R => ∑' j, ∫ t in Ioi (0 : ℝ), inner ℂ (uR R j t) (qR R j t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), F t)) := by
  refine tendsto_mode_integrals (fun j => integrable_inner_of_bounded_left (hu j) (hM j) (hq j))
    hB ?_ (fun j => mode_inner_integral_bound (hM0 j) (hu j) (hM j) (hq j) (hC j)) ?_ hF
  · intro R j
    exact (norm_integral_le_integral_norm _).trans
      (mode_inner_integral_bound (hM0 j) (huR R j) (hMR R j) (hqR R j) (hCR R j))
  · intro j
    exact tendsto_mixed_depth_pairing (hu j) (fun R => huR R j) (hq j) (fun R => hqR R j)
      (hM j) (fun R => hMR R j) (he j) (hE j) (hL j)

end BoundaryLayers.ConeGreen
