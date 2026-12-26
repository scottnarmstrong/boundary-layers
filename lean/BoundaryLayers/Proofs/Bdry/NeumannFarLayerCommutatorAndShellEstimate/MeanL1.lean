/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The segment estimate in (L^1) for the mean used in SZ16 L2117–2127. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

-- The change of variables and coordinate estimates follow
-- BoundaryLayers/Proofs/Found/ConvexPoincareAndHardy/PoincareHardy.lean.
private def along (x y : Point d) (t : ℝ) : Point d := (1 - t) • x + t • y

private theorem affineLIntegral (f : Point d → ℝ≥0∞) (hf : Measurable f)
    (a : ℝ) (ha : 1 / 2 ≤ a) (z : Point d) (A : Set (Point d)) :
    (∫⁻ x in A, f (a • x + z)) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ x, f x := by
  have ha0 : 0 < a := by linarith
  have hm : Measurable (fun x : Point d => a • x) := measurable_const_smul _
  have htrans : Measurable (fun x : Point d => f (x + z)) :=
    hf.comp (measurable_id.add_const _)
  calc
    (∫⁻ x in A, f (a • x + z)) ≤ ∫⁻ x, f (a • x + z) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal ((a ^ d)⁻¹) * ∫⁻ x, f x := by
      change (∫⁻ x, (fun u => f (u + z)) (a • x)) = _
      rw [← lintegral_map htrans hm, Measure.map_addHaar_smul volume ha0.ne', lintegral_smul_measure]
      rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_nonneg (by positivity)]
      rw [lintegral_add_right_eq_self, smul_eq_mul]
    _ ≤ _ := by
      gcongr
      rw [← inv_pow]
      gcongr
      rw [inv_le_comm₀ ha0 (by norm_num : (0 : ℝ) < 2)]
      simpa only [one_div] using ha

/-- At least one endpoint has coefficient at least one half. -/
private theorem segmentLIntegral (f : Point d → ℝ≥0∞) (hf : Measurable f)
    (A B : Set (Point d)) :
    (∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1, f (along x y t)) ≤
      max (volume A) (volume B) * (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ z, f z) := by
  let μ : Measure (Point d) := volume.restrict A
  let ν : Measure (Point d) := volume.restrict B
  let τ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hm : Measurable (fun p : (Point d × Point d) × ℝ => f (along p.1.1 p.1.2 p.2)) := by
    apply hf.comp
    unfold along
    fun_prop
  have ht : ∀ t : ℝ, Measurable (fun p : Point d × Point d => f (along p.1 p.2 t)) := by
    intro t
    apply hf.comp
    unfold along
    fun_prop
  have hb : ∀ t : ℝ, (∫⁻ x, ∫⁻ y, f (along x y t) ∂ν ∂μ) ≤
      max (volume A) (volume B) * (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ z, f z) := by
    intro t
    by_cases ht' : t ≤ 1 / 2
    · rw [lintegral_lintegral_swap (ht t).aemeasurable]
      calc
        _ ≤ ∫⁻ _, (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ z, f z) ∂ν :=
          lintegral_mono fun y => affineLIntegral f hf (1 - t) (by linarith) (t • y) A
        _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
          gcongr
          exact le_max_right _ _
    · calc
        _ ≤ ∫⁻ _, (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ z, f z) ∂μ :=
          lintegral_mono fun x => by
            simpa only [along, add_comm] using
              affineLIntegral f hf t (le_of_not_ge ht') ((1 - t) • x) B
        _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
          gcongr
          exact le_max_left _ _
  change (∫⁻ x, ∫⁻ y, ∫⁻ t, f (along x y t) ∂τ ∂ν ∂μ) ≤ _
  calc
    _ = ∫⁻ p, ∫⁻ t, f (along p.1 p.2 t) ∂τ ∂μ.prod ν :=
      (lintegral_prod _ hm.lintegral_prod_right'.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ x, ∫⁻ y, f (along x y t) ∂ν ∂μ ∂τ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      exact lintegral_congr fun t => lintegral_prod _ (ht t).aemeasurable
    _ ≤ ∫⁻ _, (max (volume A) (volume B) *
        (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ z, f z)) ∂τ :=
      lintegral_mono hb
    _ = _ := by simp [τ, Real.volume_Ioc]

private theorem norm_fderiv_apply_le_grad (v : Field d m) (x z : Point d) :
    ‖fderiv ℝ v x z‖ ≤ ‖z‖ * ‖gradVec v x‖ := by
  classical
  let T := fderiv ℝ v x
  have hz : (∑ i, z i • basis i) = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖T z‖ ^ 2 ≤ (‖z‖ * ‖gradVec v x‖) ^ 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (T z),
    EuclideanSpace.real_norm_sq_eq z, EuclideanSpace.real_norm_sq_eq (gradVec v x),
    Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcoord : T z j = ∑ i, z i * (T (basis i)) j := by
    nth_rw 1 [← hz]
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hcoord]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem SmoothNear.continuousOn_fderiv_local {K : Set (Point d)}
    {v : Field d m} (hv : SmoothNear K v) : ContinuousOn (fderiv ℝ v) K := by
  obtain ⟨V, ho, hs, hsmooth⟩ := hv
  exact ((hsmooth.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn).mono hs

private theorem SmoothNear.continuousOn_grad_local {K : Set (Point d)}
    {v : Field d m} (hv : SmoothNear K v) : ContinuousOn (gradVec v) K := by
  change ContinuousOn (fun x => WithLp.toLp 2 (fun i : Fin d × Fin m =>
    fderiv ℝ v x (basis i.1) i.2)) K
  exact (PiLp.continuous_toLp _ _).comp_continuousOn
    (continuousOn_pi.mpr fun i =>
      (PiLp.continuous_apply _ _ _).comp_continuousOn
        (hv.continuousOn_fderiv_local.clm_apply continuousOn_const))

private theorem SmoothNear.continuousOn_local {K : Set (Point d)}
    {v : Field d m} (hv : SmoothNear K v) : ContinuousOn v K := by
  obtain ⟨V, ho, hs, hsmooth⟩ := hv
  exact hsmooth.continuousOn.mono hs

private theorem SmoothNear.hasFDerivAt_local {K : Set (Point d)} {v : Field d m}
    (hv : SmoothNear K v) {x : Point d} (hx : x ∈ K) :
    HasFDerivAt v (fderiv ℝ v x) x := by
  obtain ⟨V, ho, hs, hsmooth⟩ := hv
  exact ((hsmooth.differentiableOn (by simp) x (hs hx)).differentiableAt
    (ho.mem_nhds (hs hx))).hasFDerivAt

private theorem measurable_indicator_of_continuousOn {X F : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [Zero F]
    {A : Set X} (hA : MeasurableSet A) {v : X → F} (hv : ContinuousOn v A) :
    Measurable (A.indicator v) := by
  classical
  exact hv.measurable_piecewise continuousOn_const hA

private theorem along_continuous (x y : Point d) : Continuous (along x y) := by
  unfold along
  fun_prop

private theorem along_eq_lineMap (x y : Point d) :
    along x y = AffineMap.lineMap x y :=
  funext fun t => (AffineMap.lineMap_apply_module x y t).symm

private theorem along_deriv (x y : Point d) (t : ℝ) :
    HasDerivAt (along x y) (y - x) t := by
  rw [along_eq_lineMap, show (AffineMap.lineMap x y : ℝ → Point d) =
    (fun s => s • (y - x) + x) from funext (AffineMap.lineMap_apply_module' x y)]
  simpa only [one_smul] using
    (HasDerivAt.smul_const (hasDerivAt_id' t) (y - x)).add_const x

private theorem along_mem_convex {A : Set (Point d)} (hA : Convex ℝ A)
    {x y : Point d} (hx : x ∈ A) (hy : y ∈ A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    along x y t ∈ A :=
  hA hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private theorem measure_cancel {a b c : ℝ≥0∞} (h0 : b ≠ 0) (hT : b ≠ ⊤) :
    a * b ≤ b * c → a ≤ c := by
  intro h
  have hm : (a * b) * b⁻¹ ≤ (b * c) * b⁻¹ := by gcongr
  rwa [mul_assoc, mul_comm b c, mul_assoc, ENNReal.mul_inv_cancel h0 hT,
    mul_one, mul_one] at hm

private theorem segment_norm (v : Field d m) {U : Set (Point d)}
    (hv : SmoothNear (closure U) v) (hU : Convex ℝ U) {x y : Point d}
    (hx : x ∈ U) (hy : y ∈ U) {L : ℝ} (hL : dist x y ≤ L) :
    ENNReal.ofReal ‖v x - v y‖ ≤ ENNReal.ofReal L *
      ∫⁻ t in Ioc (0 : ℝ) 1,
        U.indicator (fun z => ENNReal.ofReal ‖gradVec v z‖) (along x y t) := by
  let g := fun t => ‖gradVec v (along x y t)‖
  let w := fun t => fderiv ℝ v (along x y t) (y - x)
  have hmaps : MapsTo (along x y) (Icc 0 1) (closure U) :=
    fun _ ht => subset_closure (along_mem_convex hU hx hy ht)
  have hgc : ContinuousOn g (Icc 0 1) :=
    (hv.continuousOn_grad_local.comp (along_continuous x y).continuousOn hmaps).norm
  have hwc : ContinuousOn w (Icc 0 1) :=
    (hv.continuousOn_fderiv_local.comp (along_continuous x y).continuousOn hmaps).clm_apply
      continuousOn_const
  have hg := hgc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hw := hwc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hv.continuousOn_local.comp (along_continuous x y).continuousOn hmaps)
    (fun t ht => (hv.hasFDerivAt_local (hmaps (Ioo_subset_Icc_self ht))).comp_hasDerivAt t
      (along_deriv x y t)) hw
  change (∫ t in 0..1, w t) = v (along x y 1) - v (along x y 0) at heq
  simp only [along, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at heq
  have hnorm : ‖v x - v y‖ ≤ L * ∫ t in 0..1, g t := by
    rw [norm_sub_rev, ← heq, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one hw.norm (hg.const_mul _) fun t _ => ?_)
    refine (norm_fderiv_apply_le_grad v _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rwa [← dist_eq_norm, dist_comm]
  apply (ENNReal.ofReal_le_ofReal hnorm).trans
  rw [intervalIntegral.integral_of_le zero_le_one, ENNReal.ofReal_mul (dist_nonneg.trans hL),
    ofReal_integral_eq_lintegral_ofReal hg.1 (ae_of_all _ fun _ => norm_nonneg _)]
  have he : (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t)) =
      ∫⁻ t in Ioc (0 : ℝ) 1,
        U.indicator (fun z => ENNReal.ofReal ‖gradVec v z‖) (along x y t) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht =>
      (indicator_of_mem (along_mem_convex hU hx hy (Ioc_subset_Icc_self ht))
        (fun z => ENNReal.ofReal ‖gradVec v z‖)).symm
  rw [he]

private theorem mean_norm {U : Set (Point d)} {v : Field d m}
    (hv : IntegrableOn v U) (h0 : volume U ≠ 0) (hT : volume U ≠ ⊤) (x : Point d) :
    ENNReal.ofReal ‖v x - volumeMean U v‖ * volume U ≤
      ∫⁻ y in U, ENNReal.ofReal ‖v x - v y‖ := by
  let μ : Measure (Point d) := volume.restrict U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hT
  let : NeZero μ := ⟨fun h => h0 (Measure.restrict_eq_zero.mp h)⟩
  let f := fun y => v x - v y
  have hf : Integrable f μ := (integrable_const (v x)).sub hv
  have havg : (⨍ y, f y ∂μ) = v x - volumeMean U v := by
    rw [show f = (fun _ => v x) - v by rfl, average_sub (integrable_const _) hv, average_const]
    rw [volumeMean, average_eq, measureReal_restrict_apply_univ]
    rfl
  have hconv : ConvexOn ℝ (univ : Set (Value m)) (fun z => ‖z‖) := convexOn_univ_norm
  have hj := hconv.map_average_le continuous_norm.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hf hf.norm
  rw [havg, average_eq, show μ.real univ = (volume U).toReal by
    exact measureReal_restrict_apply_univ U, smul_eq_mul] at hj
  have hp := ENNReal.toReal_pos h0 hT
  have hr := (le_inv_mul_iff₀ hp).1 hj
  rw [← ofReal_integral_eq_lintegral_ofReal hf.norm (ae_of_all _ fun _ => norm_nonneg _),
    ← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using hr)

/-- The (L^1) deviation from the volume mean, controlled by the stacked gradient. -/
public theorem farLayer_meanL1 {U : Set (Point d)} (ho : IsOpen U) (hne : U.Nonempty)
    (hconv : Convex ℝ U) (hbd : Bornology.IsBounded U) {L : ℝ} (hL : 0 ≤ L)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ L)
    (v : Field d m) (hv : SmoothNear (closure U) v) :
    IntegrableOn v U ∧ IntegrableOn (fun x => ‖gradVec v x‖) U ∧
    IntegrableOn (fun x => ‖v x - volumeMean U v‖) U ∧
    (∫ x in U, ‖v x - volumeMean U v‖) ≤
      ((2 : ℝ) ^ d * L) * ∫ x in U, ‖gradVec v x‖ := by
  have hfinite : volume U ≠ ⊤ := hbd.measure_lt_top.ne
  have hpos : volume U ≠ 0 := (ho.measure_pos volume hne).ne'
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite
  have hc := hv.continuousOn_local
  have hg := hv.continuousOn_grad_local.norm
  have hi := Integrable.mono_measure (hc.integrableOn_compact (μ := volume) hbd.isCompact_closure)
    (Measure.restrict_mono (μ := volume) subset_closure le_rfl)
  have hgi := Integrable.mono_measure (hg.integrableOn_compact (μ := volume) hbd.isCompact_closure)
    (Measure.restrict_mono (μ := volume) subset_closure le_rfl)
  have hvi : IntegrableOn (fun x => ‖v x - volumeMean U v‖) U :=
    (hi.sub (integrable_const (volumeMean U v))).norm
  refine ⟨hi, hgi, hvi, ?_⟩
  let f := U.indicator (fun z => ENNReal.ofReal ‖gradVec v z‖)
  have hf : Measurable f :=
    measurable_indicator_of_continuousOn ho.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn (hg.mono subset_closure))
  have hs :
      (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal ‖v x - v y‖) ≤
        volume U * (ENNReal.ofReal (L * (2 : ℝ) ^ d) * ∫⁻ z, f z) := by
    calc
      _ ≤ ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal L *
          ∫⁻ t in Ioc (0 : ℝ) 1, f (along x y t) :=
        setLIntegral_mono' ho.measurableSet fun x hx => setLIntegral_mono' ho.measurableSet
          fun y hy => segment_norm v hv hconv hx hy (hdist x hx y hy)
      _ = ENNReal.ofReal L * ∫⁻ x in U, ∫⁻ y in U,
          ∫⁻ t in Ioc (0 : ℝ) 1, f (along x y t) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul hL, mul_left_comm (volume U), mul_assoc]
        gcongr
        simpa only [max_self, mul_left_comm (volume U)] using segmentLIntegral f hf U U
  have hle : (∫⁻ x in U, ENNReal.ofReal ‖v x - volumeMean U v‖) ≤
      ENNReal.ofReal (L * (2 : ℝ) ^ d) * ∫⁻ z, f z := by
    apply measure_cancel hpos hfinite
    rw [← lintegral_mul_const' _ _ hfinite]
    exact (setLIntegral_mono' ho.measurableSet fun x _ => mean_norm hi hpos hfinite x).trans hs
  rw [lintegral_indicator ho.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hvi (ae_of_all _ fun _ => norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ L * (2 : ℝ) ^ d)] at hle
  rw [mul_comm ((2 : ℝ) ^ d)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

end BoundaryLayers
