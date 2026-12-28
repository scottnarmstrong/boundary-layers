/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Torus
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smoothness of parameter integrals and bounds for periodic functions. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.RationalLayer

variable {d : ℕ}

/-- A parameter integral is smooth if all derivatives of the integrand have integrable bounds. -/
public theorem contDiff_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : E → α → F) (b : ℕ → α → ℝ) (hb : ∀ j, Integrable (b j) μ)
    (hs : ∀ᵐ a ∂μ, ContDiff ℝ ∞ (fun x => f x a)) (hm : ∀ x, AEStronglyMeasurable (f x) μ)
    (hle : ∀ᵐ a ∂μ, ∀ j x, ‖iteratedFDeriv ℝ j (fun x => f x a) x‖ ≤ b j a) :
    ContDiff ℝ ∞ (fun x => ∫ a, f x a ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F f b with
  | zero =>
    refine contDiff_zero.2 (continuous_of_dominated hm (bound := b 0) (fun x => ?_) (hb 0) ?_)
    · filter_upwards [hle] with a ha
      simpa only [norm_iteratedFDeriv_zero] using ha 0 x
    · filter_upwards [hs] with a ha
      exact ha.continuous
  | succ n ih =>
    have hm' (x : E) : AEStronglyMeasurable (fun a => fderiv ℝ (fun x => f x a) x) μ := by
      let e := Module.finBasis ℝ E
      have hv (v : E) : AEStronglyMeasurable (fun a => fderiv ℝ (fun x => f x a) x v) μ := by
        have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
          · simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          · exact inv_ne_zero (by positivity)
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun (k : ℕ) a => (((k : ℝ) + 1)⁻¹)⁻¹ • (f (x + ((k : ℝ) + 1)⁻¹ • v) a - f x a))
          (fun k => ((hm _).sub (hm x)).const_smul _) ?_
        filter_upwards [hs] with a ha
        have hdf : DifferentiableAt ℝ (fun x => f x a) x := ha.differentiable (by simp) x
        have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hz : x + (0 : ℝ) • v = x := by simp
        have hF : HasFDerivAt (fun x => f x a) (fderiv ℝ (fun x => f x a) x) (x + (0 : ℝ) • v) := by
          rw [hz]
          exact hdf.hasFDerivAt
        have hc : HasDerivAt (fun t : ℝ => f (x + t • v) a) (fderiv ℝ (fun x => f x a) x v) 0 :=
          HasFDerivAt.comp_hasDerivAt (l := fun x => f x a) (f := fun t : ℝ => x + t • v) 0 hF hline
        have h := hc.tendsto_slope_zero
        simp only [zero_add, zero_smul, add_zero] at h
        exact h.comp ht
      have he (a : α) : fderiv ℝ (fun x => f x a) x =
          ∑ i, (LinearMap.toContinuousLinearMap (e.coord i)).smulRight (fderiv ℝ (fun x => f x a) x (e i)) := by
        ext y
        conv_lhs => rw [← e.sum_repr y]
        simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply,
          LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
      rw [funext he]
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (ContinuousLinearMap.smulRightL ℝ E F (LinearMap.toContinuousLinearMap (e.coord i))).continuous
          |>.comp_aestronglyMeasurable (hv (e i))
    have hd (x : E) : HasFDerivAt (fun x => ∫ a, f x a ∂μ) (∫ a, fderiv ℝ (fun x => f x a) x ∂μ) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := b 1) (s := univ)
        (F := fun x a => f x a) (F' := fun x a => fderiv ℝ (fun x => f x a) x) univ_mem
        (Eventually.of_forall hm) ((hb 0).mono' (hm x) ?_) (hm' x) ?_ (hb 1) ?_
      · filter_upwards [hle] with a ha
        simpa only [norm_iteratedFDeriv_zero] using ha 0 x
      · filter_upwards [hle] with a ha y _
        simpa only [norm_iteratedFDeriv_one] using ha 1 y
      · filter_upwards [hs] with a ha y _
        exact (ha.differentiable (by simp) y).hasFDerivAt
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (fun x => ∫ a, f x a ∂μ) = fun x => ∫ a, fderiv ℝ (fun x => f x a) x ∂μ :=
      funext fun x => (hd x).fderiv
    rw [he]
    refine ih (fun x a => fderiv ℝ (fun x => f x a) x) (fun j => b (j + 1)) (fun j => hb _) ?_ hm' ?_
    · filter_upwards [hs] with a ha
      exact ha.fderiv_right (by simp)
    · filter_upwards [hle] with a ha j x
      rw [norm_iteratedFDeriv_fderiv]
      exact ha (j + 1) x

/-- A continuous periodic function is bounded. -/
public theorem periodic_bounded {F : Type*} [NormedAddCommGroup F] {g : Point d → F} (hg : Continuous g)
    (hp : Periodic g) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  have hK : IsCompact ((WithLp.toLp 2) '' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun x => ?_⟩
  let y : Point d := WithLp.toLp 2 fun i => Int.fract (x i)
  have hxy : y + lattice (fun i => ⌊x i⌋) = x := by
    ext i
    change Int.fract (x i) + (⌊x i⌋ : ℝ) = x i
    exact Int.fract_add_floor _
  rw [← hxy, hp]
  exact hC _ ⟨fun i => Int.fract (x i), fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩

/-- All derivatives of a smooth periodic function are bounded. -/
public theorem jet_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Point d → F}
    (hg : TorusSmooth g) (j : ℕ) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
  refine periodic_bounded (hg.1.continuous_iteratedFDeriv (mod_cast le_top)) fun x z => ?_
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) j (lattice z) x
  rw [show (fun y => g (y + lattice z)) = g from funext fun y => hg.2 y z] at h
  exact h.symm

end BoundaryLayers.RationalLayer
