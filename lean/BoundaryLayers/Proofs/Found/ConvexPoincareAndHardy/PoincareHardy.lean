/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Poincare
public import BoundaryLayers.Statements.Found.Class
public import BoundaryLayers.Statements.Found.Surface
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Segment estimates for PROOF §1.1, used in SZ16 L2117–2127 and SLN L4530–4545. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

variable {d m : ℕ}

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

private theorem memLp_two_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {A : Set (Point d)} {v : Point d → F}
    (hA : Bornology.IsBounded A) (hv : ContinuousOn v (closure A)) :
    MemLp v 2 (volume.restrict A) := by
  have h1 := hv.integrableOn_compact (μ := volume) hA.isCompact_closure
  have h2 := (hv.norm.pow 2).integrableOn_compact (μ := volume) hA.isCompact_closure
  exact ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).2 h2).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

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

private theorem sqIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ)
    (hn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (g := fun _ => (1 : ℝ))
    (show Real.HolderConjugate 2 2 from Real.HolderConjugate.two_two)
    (ae_of_all _ hn) (ae_of_all _ fun _ => zero_le_one)
    (by simpa using hf) (memLp_const _)
  have hs : (∫ x, f x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
    simpa [Real.sqrt_eq_rpow, Real.rpow_two, show (1 : ℝ) / 2 = 2⁻¹ by norm_num] using h
  have hs' := (sq_le_sq₀ (integral_nonneg hn) (by positivity)).2 hs
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (by positivity), mul_comm] at hs'

private theorem segmentFTC (v : Field d m) (A : Set (Point d))
    (hv : SmoothNear (closure A) v) (x y : Point d) {b L : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hL : dist x y ≤ L)
    (hclosed : MapsTo (along x y) (Icc 0 b) (closure A))
    (hopen : MapsTo (along x y) (Ioo 0 b) A) :
    ENNReal.ofReal (‖v (along x y b) - v x‖ ^ 2) ≤
      ENNReal.ofReal (L ^ 2) *
        ∫⁻ t in Ioc (0 : ℝ) 1,
          A.indicator (fun z => ENNReal.ofReal (‖gradVec v z‖ ^ 2)) (along x y t) := by
  let g := fun t => ‖gradVec v (along x y t)‖
  let w := fun t => fderiv ℝ v (along x y t) (y - x)
  have hgc : ContinuousOn g (Icc 0 b) :=
    (hv.continuousOn_grad_local.comp (along_continuous x y).continuousOn hclosed).norm
  have hwc : ContinuousOn w (Icc 0 b) :=
    (hv.continuousOn_fderiv_local.comp (along_continuous x y).continuousOn hclosed).clm_apply
      continuousOn_const
  have hw := hwc.intervalIntegrable_of_Icc (μ := volume) hb.le
  have hg := hgc.intervalIntegrable_of_Icc (μ := volume) hb.le
  have hg2 : IntervalIntegrable (fun t => g t ^ 2) volume 0 b :=
    (hgc.pow 2).intervalIntegrable_of_Icc hb.le
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le
    (hv.continuousOn_local.comp (along_continuous x y).continuousOn hclosed)
    (fun t ht => (hv.hasFDerivAt_local (hclosed (Ioo_subset_Icc_self ht))).comp_hasDerivAt t
      (along_deriv x y t)) hw
  have hnorm : ‖v (along x y b) - v x‖ ≤ L * ∫ t in 0..b, g t := by
    change (∫ t in 0..b, w t) = v (along x y b) - v (along x y 0) at heq
    rw [show along x y 0 = x by simp [along]] at heq
    rw [← heq, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hb.le).trans
      (intervalIntegral.integral_mono_on hb.le hw.norm (hg.const_mul _) fun t _ => ?_)
    refine (norm_fderiv_apply_le_grad v _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rwa [← dist_eq_norm, dist_comm]
  rw [intervalIntegral.integral_of_le hb.le] at hnorm
  have hn : 0 ≤ ∫ t in Ioc 0 b, g t := integral_nonneg fun _ => norm_nonneg _
  have hL0 : 0 ≤ L := (dist_nonneg (x := x) (y := y)).trans hL
  have hmem := (memLp_two_iff_integrable_sq hg.1.aestronglyMeasurable).2 hg2.1
  have hsq := sqIntegral_le hmem (fun _ => norm_nonneg _)
  rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hb.le] at hsq
  have hreal : ‖v (along x y b) - v x‖ ^ 2 ≤ L ^ 2 * ∫ t in Ioc 0 b, g t ^ 2 := by
    calc
      _ ≤ (L * ∫ t in Ioc 0 b, g t) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 hn)).2 hnorm
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        exact hsq.trans (by
          apply mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hb1)
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  rw [ENNReal.ofReal_mul (sq_nonneg L),
    ofReal_integral_eq_lintegral_ofReal hg2.1 (ae_of_all _ fun _ => sq_nonneg _),
    ← restrict_Ioo_eq_restrict_Ioc]
  apply (show Monotone (fun a : ℝ≥0∞ => ENNReal.ofReal (L ^ 2) * a) from
    fun _ _ h => by dsimp; gcongr)
  have hsub : Ioo (0 : ℝ) b ⊆ Ioc 0 1 := fun _ ht => ⟨ht.1, ht.2.le.trans hb1⟩
  calc
    _ = ∫⁻ t in Ioo 0 b,
        A.indicator (fun z => ENNReal.ofReal (‖gradVec v z‖ ^ 2)) (along x y t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [indicator_of_mem (hopen ht)]
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

private theorem integratedSegment {A B : Set (Point d)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {f : Point d → ℝ≥0∞} (hf : Measurable f)
    (Q : Point d → Point d → ℝ≥0∞) (L : ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ B, Q x y ≤
      ENNReal.ofReal (L ^ 2) * ∫⁻ t in Ioc (0 : ℝ) 1, f (along x y t)) :
    (∫⁻ x in A, ∫⁻ y in B, Q x y) ≤
      max (volume A) (volume B) *
        (ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal ((2 : ℝ) ^ d) * ∫⁻ z, f z)) := by
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y in B,
        ENNReal.ofReal (L ^ 2) * ∫⁻ t in Ioc (0 : ℝ) 1, f (along x y t) :=
      setLIntegral_mono' hA fun x hx => setLIntegral_mono' hB (h x hx)
    _ = ENNReal.ofReal (L ^ 2) *
        ∫⁻ x in A, ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1, f (along x y t) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      rw [mul_left_comm (max _ _)]
      gcongr
      exact segmentLIntegral f hf A B

private def energy {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (μ : Measure α) (u : α → F) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ

private theorem energy_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {u : α → F} (hu : MemLp u 2 μ) :
    energy μ u = ENNReal.ofReal (normLp 2 μ u ^ 2) := by
  rw [energy, ← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
    (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  have hp : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, hp,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem lpBound_of_energy {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {u : α → F} (hu : AEStronglyMeasurable u μ) {B : ℝ} (hB : 0 ≤ B)
    (h : energy μ u ≤ ENNReal.ofReal (B ^ 2)) :
    LpBound 2 μ u B := by
  have hm : MemLp u 2 μ := (memLp_two_iff_integrable_sq_norm hu).2
    ⟨(hu.norm.pow 2), (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨by simpa [exponent] using hm, (sq_le_sq₀ lpNorm_nonneg hB).1 ?_⟩
  rw [energy_eq hm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).1 h

private theorem measure_cancel {a b c : ℝ≥0∞} (h0 : b ≠ 0) (hT : b ≠ ⊤) :
    a * b ≤ b * c → a ≤ c := by
  intro h
  have hm : (a * b) * b⁻¹ ≤ (b * c) * b⁻¹ := by gcongr
  rwa [mul_assoc, mul_comm b c, mul_assoc, ENNReal.mul_inv_cancel h0 hT,
    mul_one, mul_one] at hm

private theorem meanLIntegral {U : Set (Point d)} {v : Field d m}
    (hv : MemLp v 2 (volume.restrict U))
    (hvol : volume U ≠ 0) (hfinite : volume U ≠ ⊤) (x : Point d) :
    ENNReal.ofReal (‖v x - volumeMean U v‖ ^ 2) * volume U ≤
      ∫⁻ y in U, ENNReal.ofReal (‖v x - v y‖ ^ 2) := by
  let μ : Measure (Point d) := volume.restrict U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite
  let : NeZero μ := ⟨fun h => hvol (Measure.restrict_eq_zero.mp h)⟩
  let f := fun y => v x - v y
  have hf : MemLp f 2 μ := (memLp_const (v x)).sub hv
  have hint := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hconv : ConvexOn ℝ (univ : Set (Value m)) (fun z => ‖z‖ ^ 2) := by
    exact convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hj := hconv.map_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (hf.integrable (by norm_num)) hint
  have havg : (⨍ y, f y ∂μ) = v x - volumeMean U v := by
    rw [show f = (fun _ => v x) - v by rfl, average_sub (integrable_const _)
      (hv.integrable (by norm_num)), average_const]
    rw [volumeMean, average_eq, measureReal_restrict_apply_univ]
    rfl
  rw [havg, average_eq, show μ.real univ = (volume U).toReal by
    exact measureReal_restrict_apply_univ U, smul_eq_mul] at hj
  have hp := ENNReal.toReal_pos hvol hfinite
  have hr := (le_inv_mul_iff₀ hp).1 hj
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_toReal hfinite,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using hr)

/-- The segment estimate with the volume mean as normalization. -/
public theorem ConvexMeanPoincare.proof : ConvexMeanPoincare.Stmt := by
  intro d _
  let C := Real.sqrt ((2 : ℝ) ^ d)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m U L ho hne hconv hL hdist v hv
  obtain ⟨x₀, hx₀⟩ := hne
  have hbd : Bornology.IsBounded U := (Metric.isBounded_closedBall (x := x₀) (r := L)).subset
    (fun x hx => hdist x hx x₀ hx₀)
  have hfinite : volume U ≠ ⊤ := hbd.measure_lt_top.ne
  have hpos : volume U ≠ 0 := (ho.measure_pos volume ⟨x₀, hx₀⟩).ne'
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite
  have hm := memLp_two_of_continuousOn hbd hv.continuousOn_local
  have hmg := memLp_two_of_continuousOn hbd hv.continuousOn_grad_local
  refine ⟨hm.integrable (by norm_num), hmg, ?_⟩
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  refine lpBound_of_energy ((hm.sub (memLp_const (volumeMean U v))).aestronglyMeasurable)
    (mul_nonneg (mul_nonneg hc hL.le) lpNorm_nonneg) ?_
  let f := U.indicator (fun z => ENNReal.ofReal (‖gradVec v z‖ ^ 2))
  have hf : Measurable f :=
    measurable_indicator_of_continuousOn ho.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((hv.continuousOn_grad_local.mono subset_closure).norm.pow 2))
  have hseg := integratedSegment ho.measurableSet ho.measurableSet hf
    (fun x y => ENNReal.ofReal (‖v x - v y‖ ^ 2)) L (fun x hx y hy => by
      simpa only [along, sub_self, zero_smul, one_smul, zero_add, norm_sub_rev] using
        segmentFTC v U hv x y zero_lt_one le_rfl (hdist x hx y hy)
          (fun _ ht => subset_closure (along_mem_convex hconv hx hy ht))
          (fun _ ht => along_mem_convex hconv hx hy (Ioo_subset_Icc_self ht)))
  rw [max_self, show (∫⁻ z, f z) = energy (volume.restrict U) (gradVec v) from
    lintegral_indicator ho.measurableSet _, energy_eq hmg] at hseg
  apply measure_cancel hpos hfinite
  calc
    _ = ∫⁻ x in U, ENNReal.ofReal (‖v x - volumeMean U v‖ ^ 2) * volume U := by
      exact (lintegral_mul_const' _ _ hfinite).symm
    _ ≤ _ := setLIntegral_mono' ho.measurableSet fun x _ => meanLIntegral hm hpos hfinite x
    _ ≤ _ := hseg.trans (le_of_eq (by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ d),
        ← ENNReal.ofReal_mul (sq_nonneg L)]
      congr 2
      dsimp [C]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring))

private theorem segmentExit {D : Set (Point d)} (ho : IsOpen D) (hc : Convex ℝ D)
    {x y : Point d} (hx : x ∈ D) (hy : y ∉ D) :
    ∃ b ∈ Ioc (0 : ℝ) 1, along x y b ∈ frontier D ∧
      MapsTo (along x y) (Ico 0 b) D := by
  let V := along x y ⁻¹' D
  let T := V ∩ Icc (0 : ℝ) 1
  let b := sSup T
  have hV : IsOpen V := ho.preimage (along_continuous x y)
  have hV0 : (0 : ℝ) ∈ V := by simpa [V, along] using hx
  have hV1 : (1 : ℝ) ∉ V := by simpa [V, along] using hy
  have hTc : Convex ℝ T := by
    have hVc : Convex ℝ V := by
      simpa only [V, along_eq_lineMap] using
        hc.affine_preimage (AffineMap.lineMap x y)
    exact hVc.inter (convex_Icc _ _)
  have hT0 : (0 : ℝ) ∈ T := ⟨hV0, le_rfl, zero_le_one⟩
  have hT : T.Nonempty := ⟨0, hT0⟩
  have hbd : BddAbove T := ⟨1, fun _ ht => ht.2.2⟩
  have hb1 : b ≤ 1 := csSup_le hT fun _ ht => ht.2.2
  have hb0 : 0 < b := by
    obtain ⟨c, ⟨hc0, hc1⟩, hcV⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).1
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hV0))
    have ht : c / 2 ∈ T := ⟨hcV ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exact (show 0 < c / 2 by linarith).trans_le (le_csSup hbd ht)
  have hbV : b ∉ V := by
    intro hb
    have hb1' : b < 1 := hb1.lt_of_ne (fun he => hV1 (he ▸ hb))
    obtain ⟨c, ⟨hbc, hc1⟩, hcV⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hb1').1
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hb))
    have ht : (b + c) / 2 ∈ T := ⟨hcV ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exact (not_lt_of_ge (le_csSup hbd ht)) (by linarith)
  refine ⟨b, ⟨hb0, hb1⟩, ?_, ?_⟩
  · rw [frontier, ho.interior_eq]
    exact ⟨(along_continuous x y).closure_preimage_subset D
      (closure_mono inter_subset_left (csSup_mem_closure hT hbd)), hbV⟩
  · intro t ht
    obtain ⟨s, hsT, hts⟩ := exists_lt_of_lt_csSup hT ht.2
    exact ((ordConnected_iff.mp hTc.ordConnected 0 hT0 s hsT
      (ht.1.trans hts.le) ⟨ht.1, hts.le⟩) : t ∈ T).1

private theorem exteriorVolume {D : Set (Point d)} (ho : IsOpen D)
    {p n : Point d} (hs : D ⊆ halfSpace n (inner ℝ p n)) (r : ℝ) :
    volume (D ∩ Metric.ball p r) ≤ volume (Metric.ball p r \ D) := by
  let R := fun x : Point d => p + (p - x)
  have hm : MeasurePreserving R volume volume := by
    rw [show R = (fun x => (p + p) - x) from funext fun x => by dsimp [R]; abel]
    exact Measure.measurePreserving_sub_left _ _
  rw [← hm.measure_preimage ((Metric.isOpen_ball.measurableSet.diff ho.measurableSet).nullMeasurableSet)]
  apply measure_mono
  intro x hx
  have hxb : R x ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, show R x - p = p - x by dsimp [R]; abel,
      ← dist_eq_norm, dist_comm]
    exact hx.2
  refine ⟨hxb, fun h => ?_⟩
  have h1 : inner ℝ x n < inner ℝ p n := hs hx.1
  have h2 : inner ℝ (R x) n < inner ℝ p n := hs h
  simp only [R, inner_add_left, inner_sub_left] at h2
  linarith

/-- Pair interior points with exterior points in the ball centered at the true face. -/
public theorem CapZeroPoincare.proof : CapZeroPoincare.Stmt := by
  intro d hd
  let C := 2 * Real.sqrt ((2 : ℝ) ^ d)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m Ω D n hD p hp r hr v hv hz
  obtain ⟨ho, _, hconv, _, hs, _⟩ := DomainClassBasic.proof Ω D n hd hD
  let A := D ∩ Metric.ball p r
  let B := Metric.ball p r \ D
  have hoA : IsOpen A := ho.inter Metric.isOpen_ball
  have hmB : MeasurableSet B := Metric.isOpen_ball.measurableSet.diff ho.measurableSet
  have hbdA : Bornology.IsBounded A := Metric.isBounded_ball.subset inter_subset_right
  have hbdB : Bornology.IsBounded B := Metric.isBounded_ball.subset sdiff_subset
  have hvolAB : volume A ≤ volume B := exteriorVolume ho (hs p hp).2 r
  have hfinite : volume B ≠ ⊤ := hbdB.measure_lt_top.ne
  have hpos : volume B ≠ 0 := by
    apply ne_of_gt
    apply lt_of_lt_of_le _ hvolAB
    apply hoA.measure_pos volume
    obtain ⟨x, hx, hxp⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hp) r hr
    exact ⟨x, hx, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
  have hm := memLp_two_of_continuousOn hbdA hv.continuousOn_local
  have hmg := memLp_two_of_continuousOn hbdA hv.continuousOn_grad_local
  refine ⟨hmg, lpBound_of_energy hm.aestronglyMeasurable ?_ ?_⟩
  · exact mul_nonneg (mul_nonneg (by dsimp [C]; positivity) hr.le) lpNorm_nonneg
  let f := A.indicator (fun z => ENNReal.ofReal (‖gradVec v z‖ ^ 2))
  have hf : Measurable f :=
    measurable_indicator_of_continuousOn hoA.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((hv.continuousOn_grad_local.mono subset_closure).norm.pow 2))
  have hseg := integratedSegment hoA.measurableSet hmB hf
    (fun x _ => ENNReal.ofReal (‖v x‖ ^ 2)) (2 * r) (fun x hx y hy => by
      obtain ⟨b, hb, hbfr, hinside⟩ := segmentExit ho hconv hx.1 hy.2
      have hball : MapsTo (along x y) (Icc 0 1) (Metric.ball p r) :=
        fun _ ht => along_mem_convex (convex_ball p r) hx.2 hy.1 ht
      have hco : MapsTo (along x y) (Ico 0 b) A :=
        fun _ ht => ⟨hinside ht, hball ⟨ht.1, ht.2.le.trans hb.2⟩⟩
      have hcc : MapsTo (along x y) (Icc 0 b) (closure A) := by
        rw [← closure_Ico hb.1.ne]
        exact (closure_mono hco).trans ((along_continuous x y).closure_preimage_subset A)
      have hdist : dist x y ≤ 2 * r := by
        have hx' := Metric.mem_ball.mp hx.2
        have hy' := Metric.mem_ball.mp hy.1
        rw [dist_comm y p] at hy'
        linarith [dist_triangle x p y]
      have hz' : v (along x y b) = 0 := hz ⟨hbfr, hball ⟨hb.1.le, hb.2⟩⟩
      simpa only [hz', zero_sub, norm_neg] using segmentFTC v A hv x y hb.1 hb.2 hdist
        hcc (fun _ ht => hco ⟨ht.1.le, ht.2⟩))
  rw [max_eq_right hvolAB, show (∫⁻ z, f z) = energy (volume.restrict A) (gradVec v) from
    lintegral_indicator hoA.measurableSet _, energy_eq hmg] at hseg
  apply measure_cancel hpos hfinite
  rw [energy, ← lintegral_mul_const' _ _ hfinite]
  refine (le_of_eq (lintegral_congr fun _ => by
    rw [lintegral_const, Measure.restrict_apply_univ])).trans (hseg.trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ d),
    ← ENNReal.ofReal_mul (sq_nonneg (2 * r))]
  apply le_of_eq
  congr 2
  dsimp [C]
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) ^ d by positivity)]
  ring

/-- The Hardy estimate on a finite ray. The differentiated quotient has a continuous
extension at zero because the value vanishes there. See AKMP L914–918 for the
corresponding one-dimensional estimate in the half-space calculation. -/
private theorem hardyRay {m : ℕ} {r : ℝ} (hr : 0 < r) {z w : ℝ → Value m}
    (hz : ∀ t ∈ Icc 0 r, HasDerivAt z (w t) t) (hw : ContinuousOn w (Icc 0 r))
    (hz0 : z 0 = 0) :
    (∫⁻ t in Ioo 0 r, ENNReal.ofReal (‖t⁻¹ • z t‖ ^ 2)) ≤
      4 * ∫⁻ t in Ioo 0 r, ENNReal.ofReal (‖w t‖ ^ 2) := by
  let q := dslope z 0
  have heq {t : ℝ} (ht : t ≠ 0) : q t = t⁻¹ • z t := by
    rw [show q = dslope z 0 from rfl, dslope_of_ne _ ht, slope_def_module, sub_zero, hz0, sub_zero]
  have hq : ContinuousOn q (Icc 0 r) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact (continuousAt_dslope_same.2 (hz 0 ⟨le_rfl, hr.le⟩).differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne ht0).2 (hz t ht).continuousAt.continuousWithinAt
  let F := fun t => ‖q t‖ ^ 2
  let G := fun t => ‖w t‖ ^ 2
  let P := fun t => 2 * inner ℝ (q t) (w t)
  let H := fun t => t * F t
  let μ : Measure ℝ := volume.restrict (Ioc 0 r)
  have hF : ContinuousOn F (Icc 0 r) := hq.norm.pow 2
  have hG : ContinuousOn G (Icc 0 r) := hw.norm.pow 2
  have hP : ContinuousOn P (Icc 0 r) := continuousOn_const.mul (hq.inner hw)
  have hFi : IntervalIntegrable F volume 0 r := hF.intervalIntegrable_of_Icc hr.le
  have hGi : IntervalIntegrable G volume 0 r := hG.intervalIntegrable_of_Icc hr.le
  have hPi : IntervalIntegrable P volume 0 r := hP.intervalIntegrable_of_Icc hr.le
  have hd : ∀ t ∈ Ioo 0 r, HasDerivAt H (P t - F t) t := by
    intro t ht
    have hd' := (hz t (Ioo_subset_Icc_self ht)).norm_sq.div (hasDerivAt_id' t) ht.1.ne'
    have hval : P t - F t = (2 * inner ℝ (z t) (w t) * t - ‖z t‖ ^ 2 * 1) / t ^ 2 := by
      simp only [P, F, heq ht.1.ne', real_inner_smul_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
      field_simp
    rw [hval]
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ht.1.ne'] with s hs
    change H s = ‖z s‖ ^ 2 / s
    simp only [H, F, heq hs, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow]
    rw [inv_pow, sq_abs]
    field_simp
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
    (continuousOn_id.mul hF) hd (hPi.sub hFi)
  rw [intervalIntegral.integral_sub hPi hFi, intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_of_le hr.le] at hft
  change _ = H r - H 0 at hft
  have hH : 0 ≤ H r - H 0 := by
    simpa only [H, F, zero_mul, sub_zero] using mul_nonneg hr.le (sq_nonneg ‖q r‖)
  have hle : (∫ t, F t ∂μ) ≤ ∫ t, P t ∂μ := by
    change (∫ t in Ioc 0 r, F t) ≤ ∫ t in Ioc 0 r, P t
    linarith
  have hqL : MemLp (fun t => ‖q t‖) 2 μ := (memLp_two_iff_integrable_sq
    ((hq.norm.intervalIntegrable_of_Icc (μ := volume) hr.le).1.aestronglyMeasurable)).2 hFi.1
  have hwL : MemLp (fun t => ‖w t‖) 2 μ := (memLp_two_iff_integrable_sq
    ((hw.norm.intervalIntegrable_of_Icc (μ := volume) hr.le).1.aestronglyMeasurable)).2 hGi.1
  have hprod : Integrable (fun t => ‖q t‖ * ‖w t‖) μ :=
    ((hq.norm.mul hw.norm).intervalIntegrable_of_Icc hr.le).1
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun t => norm_nonneg (q t)) (ae_of_all _ fun t => norm_nonneg (w t))
    (by simpa using hqL) (by simpa using hwL)
  have hCS' : (∫ t, ‖q t‖ * ‖w t‖ ∂μ) ≤
      Real.sqrt (∫ t, F t ∂μ) * Real.sqrt (∫ t, G t ∂μ) := by
    simpa only [F, G, Real.sqrt_eq_rpow, Real.rpow_two] using hCS
  have hbound : (∫ t, F t ∂μ) ≤ 2 * (Real.sqrt (∫ t, F t ∂μ) * Real.sqrt (∫ t, G t ∂μ)) := by
    apply hle.trans
    calc
      _ ≤ ∫ t, 2 * (‖q t‖ * ‖w t‖) ∂μ :=
        integral_mono hPi.1 (hprod.const_mul _) fun t => by
          exact mul_le_mul_of_nonneg_left (real_inner_le_norm (q t) (w t)) (by norm_num)
      _ ≤ _ := by rw [integral_const_mul]; gcongr
  have hF0 : 0 ≤ ∫ t, F t ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ ∫ t, G t ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsq := (sq_le_sq₀ hF0 (by positivity)).2 hbound
  simp only [mul_pow, Real.sq_sqrt hF0, Real.sq_sqrt hG0] at hsq
  have hreal : (∫ t, F t ∂μ) ≤ 4 * ∫ t, G t ∂μ := by
    by_contra! h
    have hpos : 0 < ∫ t, F t ∂μ := (by positivity : 0 ≤ 4 * ∫ t, G t ∂μ).trans_lt h
    have := mul_pos hpos (sub_pos.mpr h)
    nlinarith
  have hreal' := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ofReal_integral_eq_lintegral_ofReal hFi.1 (ae_of_all _ fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hGi.1 (ae_of_all _ fun _ => sq_nonneg _)] at hreal'
  change (∫⁻ t in Ioc 0 r, ENNReal.ofReal (F t)) ≤ _ at hreal'
  rw [← restrict_Ioo_eq_restrict_Ioc, ENNReal.ofReal_ofNat] at hreal'
  refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_)) hreal'
  change ENNReal.ofReal (‖t⁻¹ • z t‖ ^ 2) = ENNReal.ofReal (‖q t‖ ^ 2)
  rw [heq ht.1.ne']

private theorem collarRayEnergy {D : Set (Point d)} {n : Point d → Point d}
    {ρ : ℝ} (hρ : 0 < ρ) {y : Point d} (hn : ‖n y‖ = 1)
    (hinto : ∀ t ∈ Ioo 0 ρ, collarPoint n y t ∈ D)
    {v : Field d m} (hv : SmoothNear (closure D) v) (hz : v y = 0) :
    (∫⁻ t in Ioo 0 ρ, ENNReal.ofReal (‖t⁻¹ • v (collarPoint n y t)‖ ^ 2)) ≤
      4 * ∫⁻ t in Ioo 0 ρ, ENNReal.ofReal (‖gradVec v (collarPoint n y t)‖ ^ 2) := by
  let φ := collarPoint n y
  have hc : Continuous φ := by
    change Continuous (fun t : ℝ => y - t • n y)
    fun_prop
  have hcl : MapsTo φ (Icc 0 ρ) (closure D) := by
    rw [← closure_Ioo hρ.ne]
    exact (closure_mono (show MapsTo φ (Ioo 0 ρ) D from hinto)).trans
      (hc.closure_preimage_subset D)
  have hφ (t : ℝ) : HasDerivAt φ (-n y) t := by
    rw [show φ = (fun s : ℝ => s • (-n y) + y) from funext fun s => by
      simp only [φ, collarPoint, smul_neg, sub_eq_add_neg, add_comm]]
    simpa only [one_smul] using (HasDerivAt.smul_const (hasDerivAt_id' t) (-n y)).add_const y
  let w := fun t => fderiv ℝ v (φ t) (-n y)
  have hw : ContinuousOn w (Icc 0 ρ) :=
    (hv.continuousOn_fderiv_local.comp hc.continuousOn hcl).clm_apply continuousOn_const
  refine (hardyRay hρ (z := v ∘ φ) (w := w)
    (fun t ht => (hv.hasFDerivAt_local (hcl ht)).comp_hasDerivAt t (hφ t)) hw
    (by simpa [φ, collarPoint] using hz)).trans ?_
  apply mul_le_mul' le_rfl
  refine setLIntegral_mono' measurableSet_Ioo fun t _ => ENNReal.ofReal_le_ofReal ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
  simpa only [w, norm_neg, hn, one_mul] using norm_fderiv_apply_le_grad v (φ t) (-n y)

private theorem collarTransport {ρ c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    {D : Set (Point d)} {n : Point d → Point d} {J : Point d × ℝ → ℝ}
    (hJ : Measurable J) (hJbounds : ∀ yt ∈ frontier D ×ˢ Ioo 0 ρ, c ≤ J yt ∧ J yt ≤ C)
    (F G : Point d → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G)
    (hray : ∀ y ∈ frontier D, (∫⁻ t in Ioo 0 ρ, F (collarPoint n y t)) ≤
      4 * ∫⁻ t in Ioo 0 ρ, G (collarPoint n y t)) :
    let μ := (domainSurface D).prod (volume.restrict (Ioo 0 ρ))
    let Φ := fun yt : Point d × ℝ => collarPoint n yt.1 yt.2
    AEMeasurable Φ μ →
    Measure.map Φ (μ.withDensity (fun yt => ENNReal.ofReal (J yt))) =
      volume.restrict (boundaryStrip D ρ) →
    (∫⁻ x in boundaryStrip D ρ, F x) ≤
      ENNReal.ofReal (4 * C / c) * ∫⁻ x in boundaryStrip D ρ, G x := by
  dsimp only
  let σ := domainSurface D
  let τ : Measure ℝ := volume.restrict (Ioo 0 ρ)
  let μ := σ.prod τ
  let Φ := fun yt : Point d × ℝ => collarPoint n yt.1 yt.2
  let j := fun yt => ENNReal.ofReal (J yt)
  change AEMeasurable Φ μ → Measure.map Φ (μ.withDensity j) =
    volume.restrict (boundaryStrip D ρ) → _
  intro hΦ hmap
  have hj : AEMeasurable j μ := (ENNReal.measurable_ofReal.comp hJ).aemeasurable
  have hy : ∀ᵐ y ∂σ, y ∈ frontier D := ae_restrict_mem isClosed_frontier.measurableSet
  have hS : ∀ᵐ yt ∂μ, yt ∈ frontier D ×ˢ Ioo 0 ρ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem
      (isClosed_frontier.measurableSet.prod measurableSet_Ioo)).2
      (hy.mono fun y hy' => (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ⟨hy', ht⟩)
  have hm (f : Point d → ℝ≥0∞) (hfm : Measurable f) :
      (∫⁻ x in boundaryStrip D ρ, f x) = ∫⁻ z, j z * f (Φ z) ∂μ := by
    rw [← hmap, lintegral_map' hfm.aemeasurable
      (hΦ.mono_ac (withDensity_absolutelyContinuous μ j))]
    exact lintegral_withDensity_eq_lintegral_mul₀ hj (hfm.comp_aemeasurable hΦ)
  have hfUpper : (∫⁻ x in boundaryStrip D ρ, F x) ≤
      ENNReal.ofReal C * ∫⁻ z, F (Φ z) ∂μ := by
    rw [hm F hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hS.mono fun yt ht => ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hJbounds yt ht).2) le_rfl
  have hgLower : ENNReal.ofReal c * (∫⁻ z, G (Φ z) ∂μ) ≤
      ∫⁻ x in boundaryStrip D ρ, G x := by
    rw [hm G hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hS.mono fun yt ht => ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hJbounds yt ht).1) le_rfl
  have hInner : (∫⁻ z, F (Φ z) ∂μ) ≤ 4 * (∫⁻ z, G (Φ z) ∂μ) := by
    rw [lintegral_prod (fun z => F (Φ z)) (hF.comp_aemeasurable hΦ),
      lintegral_prod (fun z => G (Φ z)) (hG.comp_aemeasurable hΦ),
      ← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono_ae (hy.mono hray)
  have hLower' : (∫⁻ z, G (Φ z) ∂μ) ≤
      (ENNReal.ofReal c)⁻¹ * ∫⁻ x in boundaryStrip D ρ, G x := by
    apply measure_cancel ((ENNReal.ofReal_pos.mpr hc).ne') ENNReal.ofReal_ne_top
    rw [← mul_assoc, ENNReal.mul_inv_cancel ((ENNReal.ofReal_pos.mpr hc).ne')
      ENNReal.ofReal_ne_top, one_mul, mul_comm]
    exact hgLower
  calc
    _ ≤ _ := hfUpper
    _ ≤ ENNReal.ofReal C * (4 * ((ENNReal.ofReal c)⁻¹ * ∫⁻ x in boundaryStrip D ρ, G x)) :=
      mul_le_mul' le_rfl (hInner.trans (mul_le_mul' le_rfl hLower'))
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_ofNat (n := 4)]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (hc.le.trans hC),
        ← ENNReal.ofReal_mul (mul_nonneg (hc.le.trans hC) (by norm_num))]
      congr 2
      ring

/-- Domain Hardy by normal integration in the collar and cap Poincaré on the
reference domain. See PROOF §5.1. -/
public theorem DomainHardy.of_inputs (hcollar : DomainCollar.Stmt) : DomainHardy.Stmt := by
  intro d Ω hd
  let D := Ω.interior
  let n := Ω.normal
  have hD : InDomainClass Ω D n := by
    left
    exact ⟨1, le_rfl, 0, by simp [D, dilatedDomain], by simp [n, EqOn]⟩
  obtain ⟨ho, _, _, hfront, hnormal, _⟩ := DomainClassBasic.proof Ω D n hd hD
  have hne : (frontier D).Nonempty := by
    apply hfront
    let : NeZero d := ⟨by omega⟩
    intro h
    have hcu := Ω.bounded.isCompact_closure
    rw [show Ω.interior = univ from h, closure_univ] at hcu
    exact noncompact_univ (Point d) hcu
  have ⟨p, hp⟩ := hne
  obtain ⟨r₀, hr₀⟩ := (Metric.isBounded_iff_subset_closedBall p).1 Ω.bounded
  let r := max r₀ 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hcap : D ∩ Metric.ball p r = D := by
    apply inter_eq_left.2
    intro x hx
    have hdist := Metric.mem_closedBall.mp (hr₀ hx)
    exact Metric.mem_ball.mpr (by dsimp [r]; linarith [le_max_left r₀ 0])
  obtain ⟨ρ, c, C, hρ, _, hc, hC, hcoll⟩ := hcollar Ω hd
  obtain ⟨J, hJ, hJb, _, himage, hδ, hmaps⟩ := hcoll D n hD
  obtain ⟨hΦ, hmap⟩ := hmaps ρ hρ le_rfl
  obtain ⟨K, hK, hP⟩ := CapZeroPoincare.proof (d := d) hd
  let A := boundaryStrip D ρ
  have hAD : A ⊆ D := fun _ hx => hx.1
  have hAm : MeasurableSet A := ho.measurableSet.inter
    (measurableSet_lt measurable_infEDist measurable_const)
  let B := Real.sqrt (4 * C / c + (ρ⁻¹ * (K * r)) ^ 2)
  have hCpos := hc.trans_le hC
  have hsum : 0 < 4 * C / c + (ρ⁻¹ * (K * r)) ^ 2 := by positivity
  refine ⟨B, Real.sqrt_pos.2 hsum, ?_⟩
  intro m v hv hz
  have hvCap : SmoothNear (closure (D ∩ Metric.ball p r)) v := by rwa [hcap]
  obtain ⟨hGrad, hV, hValue⟩ := hP Ω D n hD p hp r hr v hvCap
    (fun x hx => hz hx.1)
  rw [hcap] at hGrad hV hValue
  have hV' : MemLp v 2 (volume.restrict D) := by simpa [exponent] using hV
  let u := fun x => (Metric.infDist x (frontier D))⁻¹ • v x
  have hδpos : ∀ x ∈ D, 0 < Metric.infDist x (frontier D) := by
    intro x hx
    apply (isClosed_frontier.notMem_iff_infDist_pos hne).1
    rw [frontier, ho.interior_eq]
    exact fun h => h.2 hx
  have hu : ContinuousOn u D := (((Metric.continuous_infDist_pt (frontier D)).continuousOn).inv₀
    (fun x hx => (hδpos x hx).ne')).smul (hv.continuousOn_local.mono subset_closure)
  let F := D.indicator fun x => ENNReal.ofReal (‖u x‖ ^ 2)
  let G := D.indicator fun x => ENNReal.ofReal (‖gradVec v x‖ ^ 2)
  have hF := measurable_indicator_of_continuousOn ho.measurableSet
    (ENNReal.continuous_ofReal.comp_continuousOn (hu.norm.pow 2))
  have hG := measurable_indicator_of_continuousOn ho.measurableSet
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((hv.continuousOn_grad_local.mono subset_closure).norm.pow 2))
  have hstrip := collarTransport hc hC hJ hJb F G hF hG (fun y hy => by
    have hinto : ∀ t ∈ Ioo 0 ρ, collarPoint n y t ∈ D := by
      intro t ht
      apply hAD
      change collarPoint n y t ∈ boundaryStrip D ρ
      rw [← himage]
      exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    have htδ : ∀ t ∈ Ioo 0 ρ, Metric.infDist (collarPoint n y t) (frontier D) = t := by
      intro t ht
      exact (congrArg ENNReal.toReal (hδ (y, t) ⟨hy, ht⟩)).trans (ENNReal.toReal_ofReal ht.1.le)
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht => indicator_of_mem (hinto t ht) _),
      setLIntegral_congr_fun measurableSet_Ioo (fun t ht => indicator_of_mem (hinto t ht) _)]
    calc
      _ = ∫⁻ t in Ioo 0 ρ, ENNReal.ofReal (‖t⁻¹ • v (collarPoint n y t)‖ ^ 2) :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
          dsimp only [u]
          rw [htδ t ht]
      _ ≤ _ := collarRayEnergy hρ (hnormal y hy).1 hinto hv (hz hy)) hΦ hmap
  have hstrip' : energy (volume.restrict A) u ≤
      ENNReal.ofReal (4 * C / c) * energy (volume.restrict D) (gradVec v) := by
    have hF' : (∫⁻ x in A, F x) = energy (volume.restrict A) u :=
      setLIntegral_congr_fun hAm fun _ hx => indicator_of_mem (hAD hx) _
    have hG' : (∫⁻ x in A, G x) = energy (volume.restrict A) (gradVec v) :=
      setLIntegral_congr_fun hAm fun _ hx => indicator_of_mem (hAD hx) _
    change (∫⁻ x in A, F x) ≤ ENNReal.ofReal (4 * C / c) * ∫⁻ x in A, G x at hstrip
    rw [hF', hG'] at hstrip
    exact hstrip.trans (mul_le_mul' le_rfl
      (lintegral_mono' (Measure.restrict_mono hAD le_rfl) le_rfl))
  have hC0 : 0 ≤ 4 * C / c := by positivity
  have hKr : 0 ≤ K * r := mul_nonneg hK.le hr.le
  have hfar : energy (volume.restrict (D \ A)) u ≤
      ENNReal.ofReal ((ρ⁻¹ * (K * r)) ^ 2) * energy (volume.restrict D) (gradVec v) := by
    have hpt : ∀ x ∈ D \ A, ‖u x‖ ≤ ρ⁻¹ * ‖v x‖ := by
      intro x hx
      have ha : ENNReal.ofReal ρ ≤ Metric.infEDist x (frontier D) :=
        le_of_not_gt (fun hlt => hx.2 ⟨hx.1, hlt⟩)
      have ha' : ρ ≤ Metric.infDist x (frontier D) :=
        (ENNReal.ofReal_le_iff_le_toReal (Metric.infEDist_ne_top hne)).1 ha
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδpos x hx.1).le)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hρ ha') (norm_nonneg _)
    calc
      _ ≤ ENNReal.ofReal (ρ⁻¹ ^ 2) * energy (volume.restrict D) v := by
        rw [energy, energy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' (ho.measurableSet.diff hAm) fun x hx => ?_).trans
          (lintegral_mono' (Measure.restrict_mono sdiff_subset le_rfl) le_rfl)
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hpt x hx))
      _ ≤ _ := by
        rw [energy_eq hV', energy_eq hGrad, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← mul_pow, mul_assoc]
        apply ENNReal.ofReal_le_ofReal
        exact (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hρ.le) lpNorm_nonneg)
          (mul_nonneg (inv_nonneg.mpr hρ.le) (mul_nonneg hKr lpNorm_nonneg))).2
          (mul_le_mul_of_nonneg_left hValue (inv_nonneg.mpr hρ.le))
  refine ⟨hGrad, lpBound_of_energy ?_ (by dsimp [B]; exact mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg) ?_⟩
  · exact ((measurable_indicator_of_continuousOn ho.measurableSet hu).aestronglyMeasurable).congr
      ((ae_restrict_mem ho.measurableSet).mono fun x hx => indicator_of_mem hx _)
  · have hsumMeas : volume.restrict A + volume.restrict (D \ A) = volume.restrict D := by
      simpa only [inter_eq_right.mpr hAD] using Measure.restrict_inter_add_sdiff D hAm (μ := volume)
    change energy (volume.restrict D) u ≤ _
    have htotal := add_le_add hstrip' hfar
    rw [← add_mul, ← ENNReal.ofReal_add hC0 (sq_nonneg _), energy_eq hGrad,
      ← ENNReal.ofReal_mul hsum.le] at htotal
    rw [mul_pow, Real.sq_sqrt hsum.le]
    exact (show energy (volume.restrict D) u =
      energy (volume.restrict A) u + energy (volume.restrict (D \ A)) u by
        unfold energy
        rw [← lintegral_add_measure, hsumMeas]).le.trans htotal

end BoundaryLayers
