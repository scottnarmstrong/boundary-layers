/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.GradientPair
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! Square-depth estimates for the exponentially decaying potentials. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

variable {U : Type*} [NormedAddCommGroup U]

local notation "depth" => volume.restrict (Ioi (0 : ℝ))

private theorem exp_square_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => Real.exp (-(c * t)) ^ 2) (Ioi (0 : ℝ)) := by
  have he (t : ℝ) : Real.exp (-(c * t)) ^ 2 = Real.exp (-(2 * c) * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact exp_neg_integrableOn_Ioi 0 (by positivity)

public theorem exp_square_bound {u : ℝ → U} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hu : AEStronglyMeasurable u depth) (hb : ∀ t ≥ 0, ‖u t‖ ≤ C * Real.exp (-(c * t))) :
    MemLp u 2 depth ∧
      Real.sqrt (squareNorm u) ≤ C * Real.sqrt (∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) ^ 2) := by
  have hi := (exp_square_integrable hc).const_mul (C ^ 2)
  have hbound : ∀ᵐ t ∂ depth, ‖u t‖ ^ 2 ≤ C ^ 2 * Real.exp (-(c * t)) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht.le) _
  have hsq : IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioi (0 : ℝ)) := by
    refine hi.mono' ((continuous_pow 2).comp_aestronglyMeasurable hu.norm) ?_
    filter_upwards [hbound] with t ht
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm hu).mpr hsq, ?_⟩
  have hI := integral_mono_ae hsq hi hbound
  rw [integral_const_mul] at hI
  exact (Real.sqrt_le_sqrt hI).trans_eq (by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC])

public theorem tendsto_squareNorm_of_exp {u : ℝ → U} {uR : ℕ → ℝ → U}
    {C c : ℝ} (hc : 0 < c)
    (hu : AEStronglyMeasurable u depth) (hUR : ∀ R, AEStronglyMeasurable (uR R) depth)
    (hb : ∀ t ≥ 0, ‖u t‖ ≤ C * Real.exp (-(c * t)))
    (hbR : ∀ R t, 0 ≤ t → ‖uR R t‖ ≤ C * Real.exp (-(c * t)))
    (hp : ∀ t ≥ 0, Tendsto (fun R => uR R t) atTop (𝓝 (u t))) :
    Tendsto (fun R => squareNorm (uR R - u)) atTop (𝓝 0) := by
  simpa only [squareNorm, integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence
      (μ := depth) (f := fun _ : ℝ => (0 : ℝ))
      (F := fun R t => ‖(uR R - u) t‖ ^ 2)
      (fun t => (2 * C) ^ 2 * Real.exp (-(c * t)) ^ 2)
      (Eventually.of_forall fun R => (continuous_pow 2).comp_aestronglyMeasurable ((hUR R).sub hu).norm)
      (Eventually.of_forall fun R => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact ((norm_sub_le _ _).trans (add_le_add (hbR R t ht.le) (hb t ht.le))).trans_eq (by ring))
      ((exp_square_integrable hc).const_mul _)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        simpa only [Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
          ((hp t ht.le).sub (tendsto_const_nhds (x := u t))).norm.pow 2))

public theorem squareNorm_add_le {u v : ℝ → U} (hu : MemLp u 2 depth) (hv : MemLp v 2 depth) :
    squareNorm (u + v) ≤ 2 * (squareNorm u + squareNorm v) := by
  have hi := hu.integrable_norm_pow (p := 2) (by decide)
  have hj := hv.integrable_norm_pow (p := 2) (by decide)
  have h := integral_mono ((hu.add hv).integrable_norm_pow (p := 2) (by decide))
    ((hi.add hj).const_mul 2) fun t =>
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u t) (v t)) 2).trans add_sq_le
  rw [integral_const_mul] at h
  change squareNorm (u + v) ≤ 2 * (∫ t in Ioi (0 : ℝ), ‖u t‖ ^ 2 + ‖v t‖ ^ 2) at h
  rwa [integral_add hi hj] at h

end BoundaryLayers.ConeGreenNeumann
