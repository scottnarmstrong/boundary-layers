/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Spectrum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-! Compactness of the bounded Taylor coefficients. -/

open ContinuousLinearMap Filter Set Metric
open scoped Topology ENNReal NNReal

noncomputable section

namespace BoundaryLayers.TailAnalytic

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
private theorem cauchy_coeff_bound {f : ℂ → F} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall z₀ r)) {C : ℝ}
    (hb : ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(cauchyPowerSeries f z₀ r).coeff n‖ ≤ C * r⁻¹ ^ n := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  apply (norm_cauchyPowerSeries_le f z₀ r n).trans
  rw [abs_of_pos hr]
  have hmem (t : ℝ) : circleMap z₀ r t ∈ closedBall z₀ r :=
    sphere_subset_closedBall (circleMap_mem_sphere z₀ hr.le t)
  have hc : Continuous (fun t => ‖f (circleMap z₀ r t)‖) :=
    (hf.comp_continuous (continuous_circleMap z₀ r) hmem).norm
  have hint : (∫ t : ℝ in 0..2 * Real.pi, ‖f (circleMap z₀ r t)‖) ≤
      ∫ _ : ℝ in 0..2 * Real.pi, C := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    exact fun t _ => hb _ (hmem t)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (∫ _ : ℝ in 0..2 * Real.pi, C) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
      positivity

/-- A coordinatewise real limit of bounded holomorphic arrays has a holomorphic germ in ℓ². -/
public theorem analytic_array_limit (f : ℕ → ℂ → PhaseMode d → F)
    (a : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (D : PhaseSeq d ℝ) (hD : ∀ j, 0 ≤ D j)
    (hf : ∀ R j, DifferentiableOn ℂ (fun z => f R z j) (closedBall (a : ℂ) r))
    (hb : ∀ R z j, z ∈ closedBall (a : ℂ) r → ‖f R z j‖ ≤ D j)
    (g : ℝ → PhaseMode d → F)
    (hg : ∀ᶠ x : ℝ in 𝓝 a, ∀ j, Tendsto (fun R => f R (x : ℂ) j) atTop (𝓝 (g x j))) :
    ∃ G : ℝ → PhaseSeq d F, AnalyticAt ℝ G a ∧ ∀ᶠ x in 𝓝 a, ∀ j, G x j = g x j := by
  have hr' : 0 < (r : ℝ) := hr
  let coeff (R : ℕ) (b : ℕ × PhaseMode d) :=
    (cauchyPowerSeries (fun z => f R z b.2) (a : ℂ) r).coeff b.1
  let radius (b : ℕ × PhaseMode d) := D b.2 * ((r : ℝ)⁻¹) ^ b.1
  let K := Set.pi univ (fun b => closedBall (0 : F) (radius b))
  let : ProperSpace F := FiniteDimensional.proper ℂ F
  have hK : IsCompact K := by
    convert isCompact_pi_infinite (s := fun b : ℕ × PhaseMode d => closedBall (0 : F) (radius b))
      (fun _ => isCompact_closedBall _ _) using 1
    ext b
    simp [K]
  have hcoeff (R : ℕ) (b : ℕ × PhaseMode d) : ‖coeff R b‖ ≤ radius b :=
    cauchy_coeff_bound hr' (hf R b.2).continuousOn (fun z hz => hb R z b.2 hz) b.1
  have hcoeffK (R : ℕ) : coeff R ∈ K := by
    intro b _
    simpa only [mem_closedBall, dist_zero_right] using hcoeff R b
  obtain ⟨c, hc, φ, hφ, hlim⟩ := hK.isSeqCompact hcoeffK
  have hcn (n : ℕ) (j : PhaseMode d) : ‖c (n, j)‖ ≤ D j * ((r : ℝ)⁻¹) ^ n := by
    simpa only [mem_closedBall, dist_zero_right] using hc (n, j) (mem_univ _)
  let A (n : ℕ) : PhaseSeq d F :=
    ⟨fun j => c (n, j), (lp.memℓp ((((r : ℝ)⁻¹) ^ n) • D)).mono fun j => by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      exact hcn n j⟩
  have hA (n : ℕ) : ‖A n‖ ≤ ((r : ℝ)⁻¹) ^ n * ‖D‖ := by
    calc
      _ ≤ ‖((((r : ℝ)⁻¹) ^ n) • D)‖ := by
        apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
        intro j
        rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (hD j), mul_comm]
        exact hcn n j
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  let p : FormalMultilinearSeries ℂ ℂ (PhaseSeq d F) :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (A n)
  have hp : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound ‖D‖
    intro n
    rw [show ‖p n‖ = ‖A n‖ from ContinuousMultilinearMap.norm_mkPiRing (A n)]
    refine (mul_le_mul_of_nonneg_right (hA n) (by positivity)).trans_eq ?_
    rw [← mul_right_comm, ← mul_pow, inv_mul_cancel₀ hr'.ne', one_pow, one_mul]
  have hp₀ : 0 < p.radius := (ENNReal.coe_pos.mpr hr).trans_le hp
  let G : ℝ → PhaseSeq d F := fun x => p.sum ((x : ℂ) - a)
  have hG : AnalyticAt ℝ G a := by
    have hs : AnalyticAt ℝ p.sum (0 : ℂ) :=
      (p.hasFPowerSeriesOnBall hp₀).analyticAt.restrictScalars
    have ht : AnalyticAt ℝ (fun x : ℝ => (x : ℂ) - a) a :=
      (Complex.ofRealCLM.analyticAt a).sub analyticAt_const
    have hs' : AnalyticAt ℝ p.sum ((a : ℂ) - a) := by simpa only [sub_self] using hs
    exact AnalyticAt.comp (f := fun x : ℝ => (x : ℂ) - a) (x := a) hs' ht
  refine ⟨G, hG, ?_⟩
  filter_upwards [Metric.ball_mem_nhds a hr', hg] with x hx hxg
  intro j
  let w := (x : ℂ) - a
  have hw : ‖w‖ < (r : ℝ) := by
    rw [show w = ((x - a : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, ← dist_eq_norm]
    exact Metric.mem_ball.mp hx
  have hw' : w ∈ eball 0 (r : ENNReal) := by
    simpa only [mem_eball_zero_iff, ← coe_nnnorm, NNReal.coe_lt_coe, enorm_lt_coe] using hw
  have hs (R : ℕ) :
      (∑' n, w ^ n • coeff R (n, j)) = f R (x : ℂ) j := by
    have hh := ((hf R j).hasFPowerSeriesOnBall hr).hasSum hw'
    have he : (a : ℂ) + w = (x : ℂ) := by dsimp [w]; ring
    rw [he] at hh
    simpa only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Fin.prod_const,
      coeff] using hh.tsum_eq
  have hseq (n : ℕ) :
      Tendsto (fun k => w ^ n • coeff (φ k) (n, j)) atTop (𝓝 (w ^ n • c (n, j))) :=
    (((continuous_const_smul (w ^ n)).comp (continuous_apply (n, j))).tendsto c).comp hlim
  have hsmall : ‖w‖ * (r : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one hr').mpr hw
  have hsumm := (summable_geometric_of_lt_one (by positivity : 0 ≤ ‖w‖ * (r : ℝ)⁻¹)
    hsmall).mul_left (D j)
  have hdom : ∀ k n, ‖w ^ n • coeff (φ k) (n, j)‖ ≤ D j * (‖w‖ * (r : ℝ)⁻¹) ^ n := by
    intro k n
    rw [norm_smul, norm_pow, mul_pow, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hcoeff (φ k) (n, j)) (by positivity)
  have ht := tendsto_tsum_of_dominated_convergence hsumm hseq (Eventually.of_forall hdom)
  simp_rw [hs] at ht
  have hEq := tendsto_nhds_unique ht ((hxg j).comp hφ.tendsto_atTop)
  have hmap := (lp.evalCLM ℂ (fun _ : PhaseMode d => F) 2 j).map_tsum
    (p.hasSum (Metric.eball_subset_eball hp hw')).summable
  change _ = g x j
  rw [← hEq]
  simpa only [G, w, A, p, FormalMultilinearSeries.sum, lp.evalCLM,
    LinearMap.mkContinuous_apply, lp.evalₗ_apply, map_smul,
    ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const] using hmap

end BoundaryLayers.TailAnalytic
