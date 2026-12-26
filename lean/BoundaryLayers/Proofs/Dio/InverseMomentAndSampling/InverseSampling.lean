/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Normals
public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped ENNReal

namespace BoundaryLayers

/-- Layer cake split at one, following SZ16 L2748–2763. -/
private theorem integrable_rpow_of_tail {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : μ univ ≠ ∞) {f : X → ℝ}
    (hf : Measurable f) (hf₀ : 0 ≤ᵐ[μ] f) {q b C : ℝ}
    (hq : 0 < q) (hqb : q < b) (hC : 0 < C)
    (htail : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≤ ENNReal.ofReal (C * t ^ (-b))) :
    Integrable (fun x => f x ^ q) μ := by
  have hmeas : Measurable (fun x => f x ^ q) := hf.pow_const q
  have hnonneg : 0 ≤ᵐ[μ] (fun x => f x ^ q) := hf₀.mono fun x hx => Real.rpow_nonneg hx q
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnonneg,
    lintegral_rpow_eq_lintegral_meas_lt_mul μ hf₀ hf.aemeasurable hq,
    ← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hsmall : IntegrableOn (fun t : ℝ => t ^ (q - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < q - 1 by linarith)).1
  have hlarge : IntegrableOn (fun t : ℝ => C * t ^ (q - 1 - b)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (show q - 1 - b < -1 by linarith) zero_lt_one).const_mul C
  have hlow :
      (∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < f x} * ENNReal.ofReal (t ^ (q - 1))) ≤
        μ univ * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q - 1)) := by
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (q - 1))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    exact lintegral_mono fun t => mul_le_mul' (measure_mono (subset_univ _)) le_rfl
  have hhigh :
      (∫⁻ t in Ioi (1 : ℝ), μ {x | t < f x} * ENNReal.ofReal (t ^ (q - 1))) ≤
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (C * t ^ (q - 1 - b)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    calc
      _ ≤ ENNReal.ofReal (C * t ^ (-b)) * ENNReal.ofReal (t ^ (q - 1)) :=
        mul_le_mul' (htail t ht₀) le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg ht₀.le _)),
          mul_assoc, ← Real.rpow_add ht₀, show -b + (q - 1) = q - 1 - b by linarith]
  have hsmall₀ : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun t => t ^ (q - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hlarge₀ : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun t => C * t ^ (q - 1 - b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans ht.le) _)
  have hsmallFinite := (hasFiniteIntegral_iff_ofReal hsmall₀).mp hsmall.2
  have hlargeFinite := (hasFiniteIntegral_iff_ofReal hlarge₀).mp hlarge.2
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨hlow.trans_lt (ENNReal.mul_lt_top hμ.lt_top hsmallFinite),
      hhigh.trans_lt hlargeFinite⟩)).ne

variable {d : ℕ}

private theorem ae_surface_boundary (Ω : Domain d) :
    ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem surface_univ_ne_top (hball : DomainSurfaceBall.Stmt)
    (hd : 2 ≤ d) (Ω : Domain d) : surface Ω univ ≠ ∞ := by
  have hclass : InDomainClass Ω Ω.interior Ω.normal := by
    left
    exact ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  obtain ⟨R, hR, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hupper⟩ := hball Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 R :=
    (ae_surface_boundary Ω).mono fun _ hx _ => hsub hx
  exact ((measure_mono_ae hcover).trans_lt
    ((hupper Ω.interior Ω.normal hclass 0 R hR).trans_lt ENNReal.ofReal_lt_top)).ne

/-- The global inverse moment from the weak tail in SZ16 L2730–2737,
using the layer-cake argument at L2748–2763. -/
public theorem DioInverseMoment.of_inputs
    (htail : DioBoundaryTail.Stmt (d := d)) (hball : DomainSurfaceBall.Stmt) :
    DioInverseMoment.Stmt (d := d) := by
  intro hd Ω q hq hqb
  obtain ⟨hk, hpos, C, hC, htail⟩ := htail hd Ω
  have hinv : Measurable (fun x => (boundaryKappa Ω x)⁻¹) := hk.inv
  have hinv₀ : 0 ≤ᵐ[surface Ω] (fun x => (boundaryKappa Ω x)⁻¹) :=
    hpos.mono fun _ hx => (inv_pos.mpr hx.1).le
  have hdist (t : ℝ) (ht : 0 < t) :
      surface Ω {x | t < (boundaryKappa Ω x)⁻¹} ≤
        ENNReal.ofReal (C * t ^ (-(↑(d - 1) : ℝ))) := by
    have hsub : {x | t < (boundaryKappa Ω x)⁻¹} ≤ᵐ[surface Ω]
        {x | boundaryKappa Ω x < t⁻¹} := by
      filter_upwards [hpos] with x hx hxt
      exact (inv_lt_inv₀ (inv_pos.mpr ht) hx.1).mp (by simpa only [inv_inv] using hxt)
    calc
      _ ≤ surface Ω {x | boundaryKappa Ω x < t⁻¹} := measure_mono_ae hsub
      _ ≤ _ := by
        simpa only [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
          using htail t⁻¹ (inv_pos.mpr ht)
  have hint : Integrable (fun x => boundaryKappa Ω x ^ (-q)) (surface Ω) := by
    have hp := integrable_rpow_of_tail (surface_univ_ne_top hball hd Ω) hinv hinv₀ hq hqb hC hdist
    refine hp.congr ?_
    filter_upwards [hpos] with x hx
    exact (Real.inv_rpow hx.1.le _).trans (Real.rpow_neg hx.1.le _).symm
  exact ⟨max 1 (∫ x, boundaryKappa Ω x ^ (-q) ∂surface Ω),
    zero_lt_one.trans_le (le_max_left _ _), hint, le_max_right _ _⟩

/-- Good-point sampling from the tail and lower surface density.
See AKMP L507–525 and L633–637, and SZ16 L2722–2746. -/
public theorem DioGoodSample.of_inputs
    (htail : DioBoundaryTail.Stmt (d := d)) (hlower : DioSurfaceBallLower.Stmt (d := d)) :
    DioGoodSample.Stmt (d := d) := by
  intro hd Ω
  obtain ⟨_, _, C, hC, htail⟩ := htail hd Ω
  obtain ⟨a, ha, hball⟩ := hlower hd Ω
  let c := min 1 (a / (2 * C))
  have hc : 0 < c := lt_min zero_lt_one (div_pos ha (by positivity))
  have hdim : 1 ≤ d - 1 := Nat.le_sub_of_add_le hd
  have hcpow : c ^ (d - 1) ≤ c := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hc.le (min_le_left _ _) hdim : c ^ (d - 1) ≤ c ^ 1)
  have hstrict : C * c ^ (d - 1) < a := by
    have hdiv : c * (2 * C) ≤ a :=
      (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hcpow hC.le
    nlinarith
  refine ⟨c, hc, ?_⟩
  intro good hgood x hx r hr hr₁
  have hsmall : surface Ω {z | boundaryKappa Ω z < c * r} < surface Ω (Metric.ball x r) := by
    calc
      _ ≤ ENNReal.ofReal (C * (c * r) ^ (d - 1)) := htail _ (mul_pos hc hr)
      _ < ENNReal.ofReal (a * r ^ (d - 1)) := by
        rw [mul_pow, ← mul_assoc]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos ha (pow_pos hr _))).mpr
          (mul_lt_mul_of_pos_right hstrict (pow_pos hr _))
      _ ≤ _ := by simpa only [min_eq_left hr₁] using hball x hx r hr
  by_contra! hnone
  have hb : Metric.ball x r ≤ᵐ[surface Ω] {z | boundaryKappa Ω z < c * r} := by
    filter_upwards [ae_surface_boundary Ω, hgood] with z hz hzg hzr
    exact hnone z ⟨hz, hzg⟩ (by simpa only [dist_comm] using Metric.mem_ball.mp hzr)
  exact hsmall.not_ge (measure_mono_ae hb)

end BoundaryLayers
