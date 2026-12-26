/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Comparison
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Surface annuli with the growth of a codimension-one measure.
SZ16 L1993–2017 and L2064–2076. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- The tail of the mixed derivative kernel costs the inverse inner radius.
SZ16 L2014–2016 and L2070–2076. -/
public theorem comparisonSurfaceTail (hd : 1 ≤ d) (μ : Measure (Point d))
    (x : Point d) (s A : ℝ) (hs : 0 < s) (hA : 0 ≤ A)
    (hball : ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ (d - 1))) :
    let S := (Metric.ball x s)ᶜ
    let f := fun y => (dist x y ^ d)⁻¹
    Integrable f (μ.restrict S) ∧
      (∫ y in S, f y ∂μ) ≤ (2 : ℝ) ^ d * A / s := by
  let S := (Metric.ball x s)ᶜ
  let f := fun y => (dist x y ^ d)⁻¹
  let F := fun y => ENNReal.ofReal (f y)
  let R := fun j : ℕ => (2 : ℝ) ^ j * s
  let T := fun j => Metric.ball x (R (j + 1)) \ Metric.ball x (R j)
  have hp (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hsuc (j : ℕ) : R (j + 1) = 2 * R j := by dsimp [R]; rw [pow_succ]; ring
  have hcover : S ⊆ ⋃ j, T j := by
    intro y hy
    have hsy : s ≤ dist y x := le_of_not_gt hy
    have hex : ∃ j, dist y x < R j := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (dist y x / s) (by norm_num : (1 : ℝ) < 2)
      exact ⟨j, (div_lt_iff₀ hs).1 hj⟩
    apply mem_iUnion.mpr
    cases hj : Nat.find hex with
    | zero => exact ((not_lt_of_ge hsy) (by simpa [hj, R] using Nat.find_spec hex)).elim
    | succ j =>
      refine ⟨j, ?_, ?_⟩
      · exact Metric.mem_ball.2 (by simpa only [hj, Nat.succ_eq_add_one] using Nat.find_spec hex)
      · exact fun h => Nat.find_min hex (by omega : j < Nat.find hex) (Metric.mem_ball.1 h)
  have hring (j : ℕ) : (∫⁻ y in T j, F y ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * A / s) * (2⁻¹ : ℝ≥0∞) ^ j := by
    have ht : MeasurableSet (T j) := Metric.isOpen_ball.measurableSet.diff
      Metric.isOpen_ball.measurableSet
    have hpow (y : Point d) (hy : y ∈ T j) :
        f y ≤ (R j ^ d)⁻¹ := by
      have hy' : R j ≤ dist x y := by rw [dist_comm]; exact le_of_not_gt hy.2
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (hp j).le hy' _)
    calc
      _ ≤ ∫⁻ _ in T j, ENNReal.ofReal ((R j ^ d)⁻¹) ∂μ :=
        setLIntegral_mono' ht fun y hy => ENNReal.ofReal_le_ofReal (hpow y hy)
      _ = ENNReal.ofReal ((R j ^ d)⁻¹) * μ (T j) := by simp
      _ ≤ ENNReal.ofReal ((R j ^ d)⁻¹) * ENNReal.ofReal (A * R (j + 1) ^ (d - 1)) := by
        gcongr
        exact (measure_mono sdiff_subset).trans (hball _ (hp _))
      _ = _ := by
        have hj : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
          rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
            ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
          norm_num
        rw [hj, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hsuc, show R j ^ d = R j ^ (d - 1) * R j by
          nth_rw 1 [show d = d - 1 + 1 by omega]
          rw [pow_succ], mul_pow]
        have hR : R j ≠ 0 := (hp j).ne'
        have hT : R j ^ (d - 1) ≠ 0 := pow_ne_zero _ hR
        have hE : (2 : ℝ) ^ j ≠ 0 := by positivity
        rw [inv_pow]
        field_simp
        rw [show R j = (2 : ℝ) ^ j * s from rfl]
        ring
  have htotal : (∫⁻ y in S, F y ∂μ) ≤ ENNReal.ofReal ((2 : ℝ) ^ d * A / s) := calc
    _ ≤ ∫⁻ y in ⋃ j, T j, F y ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' j, ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * A / s) * (2⁻¹ : ℝ≥0∞) ^ j :=
      (lintegral_iUnion_le T F).trans (ENNReal.tsum_le_tsum hring)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← show ENNReal.ofReal 2 = 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      nth_rw 2 [show d = d - 1 + 1 by omega]
      rw [pow_succ]
      ring
  have hf : Measurable f := (continuous_const.dist continuous_id).measurable.pow_const d |>.inv
  have hf0 : 0 ≤ᵐ[μ.restrict S] f := ae_of_all _ fun y => by dsimp [f]; positivity
  have hi : Integrable f (μ.restrict S) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hf0).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htotal)
  refine ⟨hi, ?_⟩
  change (∫ y in S, f y ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hi.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ d * A / s)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal

/-- The local integral of the mixed derivative kernel multiplied by a
quadratic distance is controlled by the outer radius. SZ16 L2010–2017. -/
public theorem comparisonSurfaceMoment (hd : 2 ≤ d) (μ : Measure (Point d))
    (x : Point d) (R A : ℝ) (hR : 0 < R) (hA : 0 ≤ A)
    (hball : ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ (d - 1))) :
    let S := Metric.ball x R
    let f := fun y => dist x y ^ 2 / dist x y ^ d
    Integrable f (μ.restrict S) ∧
      (∫ y in S, f y ∂μ) ≤ (2 : ℝ) ^ d * A * R := by
  let S := Metric.ball x R
  let f := fun y => dist x y ^ 2 / dist x y ^ d
  let F := fun y => ENNReal.ofReal (f y)
  let r := fun j : ℕ => R * (2 : ℝ)⁻¹ ^ j
  let T := fun j => Metric.ball x (r j) \ Metric.ball x (r (j + 1))
  have hp (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hsuc (j : ℕ) : r (j + 1) = r j / 2 := by dsimp [r]; rw [pow_succ]; ring
  have hcover : S ⊆ {x} ∪ ⋃ j, T j := by
    intro y hy
    by_cases h : y = x
    · exact Or.inl h
    · have hdist : 0 < dist y x := dist_pos.mpr h
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hdist hR)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hex : ∃ j, r j ≤ dist y x :=
        ⟨j, by simpa only [r, mul_comm R] using (le_div_iff₀ hR).1 hj.le⟩
      refine Or.inr (mem_iUnion.mpr ?_)
      cases hj : Nat.find hex with
      | zero =>
        have hh := Nat.find_spec hex
        rw [hj] at hh
        exact ((not_le_of_gt (Metric.mem_ball.1 hy)) (by simpa [r] using hh)).elim
      | succ j =>
        refine ⟨j, Metric.mem_ball.2 (lt_of_not_ge (Nat.find_min hex (by omega))), ?_⟩
        intro hh
        exact (not_lt_of_ge (by simpa only [hj, Nat.succ_eq_add_one] using Nat.find_spec hex))
          (Metric.mem_ball.1 hh)
  have hring (j : ℕ) : (∫⁻ y in T j, F y ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d - 2) * A * R) * (2⁻¹ : ℝ≥0∞) ^ j := by
    have ht : MeasurableSet (T j) := Metric.isOpen_ball.measurableSet.diff
      Metric.isOpen_ball.measurableSet
    have hpow (y : Point d) (hy : y ∈ T j) :
        f y ≤ (r (j + 1) ^ (d - 2))⁻¹ := by
      have hy' : r (j + 1) ≤ dist x y := by rw [dist_comm]; exact le_of_not_gt hy.2
      have hpos := (hp (j + 1)).trans_le hy'
      have he : f y = (dist x y ^ (d - 2))⁻¹ := by
        dsimp [f]
        rw [show dist x y ^ d = dist x y ^ (d - 2) * dist x y ^ 2 by
          rw [← pow_add, show d - 2 + 2 = d by omega]]
        field_simp
      rw [he]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (hp _).le hy' _)
    calc
      _ ≤ ∫⁻ _ in T j, ENNReal.ofReal ((r (j + 1) ^ (d - 2))⁻¹) ∂μ :=
        setLIntegral_mono' ht fun y hy => ENNReal.ofReal_le_ofReal (hpow y hy)
      _ = ENNReal.ofReal ((r (j + 1) ^ (d - 2))⁻¹) * μ (T j) := by simp
      _ ≤ ENNReal.ofReal ((r (j + 1) ^ (d - 2))⁻¹) * ENNReal.ofReal (A * r j ^ (d - 1)) := by
        gcongr
        exact (measure_mono sdiff_subset).trans (hball _ (hp _))
      _ = _ := by
        have hj : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
          rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
            ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
          norm_num
        rw [hj, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hsuc, show d - 1 = d - 2 + 1 by omega, pow_succ, div_pow]
        have hT : r j ^ (d - 2) ≠ 0 := pow_ne_zero _ (hp j).ne'
        field_simp
        rw [show r j = R * (2 : ℝ)⁻¹ ^ j from rfl]
        ring
  have hz : (∫⁻ y in {x}, F y ∂μ) = 0 := by
    rw [← lintegral_zero (μ := μ.restrict {x})]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_singleton x)] with y hy
    rw [mem_singleton_iff.1 hy]
    simp [F, f]
  have htotal : (∫⁻ y in S, F y ∂μ) ≤ ENNReal.ofReal ((2 : ℝ) ^ d * A * R) := calc
    _ ≤ ∫⁻ y in {x} ∪ ⋃ j, T j, F y ∂μ := lintegral_mono_set hcover
    _ ≤ (∫⁻ y in {x}, F y ∂μ) + ∫⁻ y in ⋃ j, T j, F y ∂μ := lintegral_union_le ..
    _ ≤ ∑' j, ENNReal.ofReal ((2 : ℝ) ^ (d - 2) * A * R) * (2⁻¹ : ℝ≥0∞) ^ j := by
      rw [hz, zero_add]
      exact (lintegral_iUnion_le T F).trans (ENNReal.tsum_le_tsum hring)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← show ENNReal.ofReal 2 = 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have he : (2 : ℝ) ^ d = 2 ^ (d - 2) * 2 ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [he]
      have h : 0 ≤ (2 : ℝ) ^ (d - 2) * A * R := by positivity
      nlinarith
  have hf : Measurable f := ((continuous_const.dist continuous_id).pow 2).measurable.div
    ((continuous_const.dist continuous_id).pow d).measurable
  have hf0 : 0 ≤ᵐ[μ.restrict S] f := ae_of_all _ fun y => by dsimp [f]; positivity
  have hi : Integrable f (μ.restrict S) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hf0).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htotal)
  refine ⟨hi, ?_⟩
  change (∫ y in S, f y ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hi.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ d * A * R)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal

/-- Combine the inverse-radius tail and the local quadratic moment.
The observation point is at distance at most twice the patch radius from
the tangent center. SZ16 L1998–2017. -/
public theorem comparisonNearEnvelope (hd : 2 ≤ d) (μ : Measure (Point d))
    (x p : Point d) (s R r A : ℝ) (hs : 0 < s) (hR : 0 < R)
    (_hr : 0 ≤ r) (hA : 0 ≤ A) (hxp : dist x p ≤ 2 * r)
    (hrR : r ≤ R)
    (hball : ∀ t > 0, μ (Metric.ball x t) ≤ ENNReal.ofReal (A * t ^ (d - 1))) :
    let T := Metric.ball p (2 * R) ∩ (Metric.ball x s)ᶜ
    let F := fun y => T.indicator (fun y => dist y p ^ 2 / dist x y ^ d) y
    Measurable F ∧ (∀ y, 0 ≤ F y) ∧ Integrable F μ ∧
      (∫ y, F y ∂μ) ≤ (8 * (2 : ℝ) ^ d * A) * (r ^ 2 / s + R) := by
  let T := Metric.ball p (2 * R) ∩ (Metric.ball x s)ᶜ
  let F := T.indicator (fun y => dist y p ^ 2 / dist x y ^ d)
  let f := (Metric.ball x s)ᶜ.indicator (fun y => (dist x y ^ d)⁻¹)
  let g := (Metric.ball x (4 * R)).indicator (fun y => dist x y ^ 2 / dist x y ^ d)
  have hT : MeasurableSet T := Metric.isOpen_ball.measurableSet.inter
    Metric.isOpen_ball.measurableSet.compl
  have hFm : Measurable F := (((continuous_id.dist continuous_const).measurable.pow_const 2).div
    ((continuous_const.dist continuous_id).measurable.pow_const d)).indicator hT
  have hF0 (y : Point d) : 0 ≤ F y := indicator_nonneg (fun _ _ => by positivity) y
  obtain ⟨hi, htail⟩ := comparisonSurfaceTail (show 1 ≤ d by omega) μ x s A hs hA hball
  obtain ⟨hj, hmoment⟩ := comparisonSurfaceMoment hd μ x (4 * R) A (by positivity) hA hball
  have hfi : Integrable f μ := (integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).2 hi
  have hgi : Integrable g μ := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hj
  have hpoint (y : Point d) : F y ≤ (8 * r ^ 2) * f y + 2 * g y := by
    by_cases hy : y ∈ T
    · have hyx : y ∈ Metric.ball x (4 * R) := by
        apply Metric.mem_ball.2
        have hh := Metric.mem_ball.1 hy.1
        linarith [dist_triangle y p x, dist_comm p x]
      have hxp' : dist y p ≤ dist x y + 2 * r := by
        linarith [dist_triangle y x p, dist_comm y x]
      have hsq : dist y p ^ 2 ≤ 2 * dist x y ^ 2 + 8 * r ^ 2 := by
        have h := pow_le_pow_left₀ (dist_nonneg : 0 ≤ dist y p) hxp' 2
        nlinarith [sq_nonneg (dist x y - 2 * r)]
      rw [show F y = dist y p ^ 2 / dist x y ^ d from indicator_of_mem hy _,
        show f y = (dist x y ^ d)⁻¹ from indicator_of_mem hy.2 _,
        show g y = dist x y ^ 2 / dist x y ^ d from indicator_of_mem hyx _]
      calc
        _ ≤ (2 * dist x y ^ 2 + 8 * r ^ 2) / dist x y ^ d :=
          div_le_div_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    · rw [show F y = 0 from indicator_of_notMem hy _]
      have hf0 : 0 ≤ f y := indicator_nonneg (fun _ _ => by positivity) y
      have hg0 : 0 ≤ g y := indicator_nonneg (fun _ _ => by positivity) y
      positivity
  have hmajor := (hfi.const_mul (8 * r ^ 2)).add (hgi.const_mul 2)
  have hFi : Integrable F μ :=
    hmajor.mono' hFm.aestronglyMeasurable (ae_of_all _ fun y => by
      simpa only [Real.norm_of_nonneg (hF0 y), Pi.add_apply] using hpoint y)
  refine ⟨hFm, hF0, hFi, ?_⟩
  have hI := integral_mono_ae hFi hmajor (ae_of_all _ hpoint)
  simp only [Pi.add_apply] at hI
  rw [integral_add (hfi.const_mul _) (hgi.const_mul _), integral_const_mul, integral_const_mul] at hI
  have hf' : (∫ y, f y ∂μ) ≤ (2 : ℝ) ^ d * A / s := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet.compl]
    exact htail
  have hg' : (∫ y, g y ∂μ) ≤ (2 : ℝ) ^ d * A * (4 * R) := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet]
    exact hmoment
  calc
    _ ≤ (8 * r ^ 2) * ((2 : ℝ) ^ d * A / s) + 2 * ((2 : ℝ) ^ d * A * (4 * R)) :=
      hI.trans (add_le_add (mul_le_mul_of_nonneg_left hf' (by positivity))
        (mul_le_mul_of_nonneg_left hg' (by norm_num)))
    _ = _ := by ring

/-- The graph test has compact support within the chart, so integrating the
primitive by parts has no edge term. SZ16 L1976–1987. -/
public theorem comparisonGraphIntegrationByParts {m : ℕ}
    {U : Set (Point d)} (hU : IsOpen U) {S φ : Field d m}
    (hS : ContDiffOn ℝ ∞ S U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hsub : tsupport φ ⊆ U) (hc : HasCompactSupport φ) (v : Point d) :
    Integrable (fun z => inner ℝ (fderiv ℝ S z v) (φ z)) ∧
    Integrable (fun z => inner ℝ (S z) (fderiv ℝ φ z v)) ∧
      (∫ z, inner ℝ (fderiv ℝ S z v) (φ z)) =
        -(∫ z, inner ℝ (S z) (fderiv ℝ φ z v)) := by
  let K := tsupport φ
  have hφg : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z ∈ K
    · exact hφ.contDiffAt (hU.mem_nhds (hsub hz))
    · have he : φ =ᶠ[nhds z] (0 : Field d m) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hI {f : Point d → ℝ} (hf : ContinuousOn f K) (hz : ∀ z ∉ K, f z = 0) :
      Integrable f := (hf.integrableOn_compact hc).integrable_of_ae_notMem_eq_zero (ae_of_all _ hz)
  have hSl : ContinuousOn (fun z => fderiv ℝ S z v) K :=
    ((hS.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).mono hsub
  have hdφ : ContinuousOn (fun z => fderiv ℝ φ z v) K :=
    ((hφg.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hi : Integrable (fun z => inner ℝ (fderiv ℝ S z v) (φ z)) := by
    refine hI (hSl.inner hφg.continuous.continuousOn) fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_right]
  have hj : Integrable (fun z => inner ℝ (S z) (fderiv ℝ φ z v)) := by
    refine hI ((hS.continuousOn.mono hsub).inner hdφ) fun z hz => ?_
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply, inner_zero_right]
  have hk : Integrable (fun z => inner ℝ (S z) (φ z)) := by
    refine hI ((hS.continuousOn.mono hsub).inner hφg.continuous.continuousOn) fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_right]
  refine ⟨hi, hj, ?_⟩
  have ht := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := v) hi hj hk
    (fun z hz => (hS.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp))
    (fun z _ => hφg.differentiable (by simp) z)
  change (∫ z, inner ℝ (S z) (fderiv ℝ φ z v)) =
    -(∫ z, inner ℝ (fderiv ℝ S z v) (φ z)) at ht
  rw [ht, neg_neg]

/-- Pull back the supported near pairing with the surface density.
SZ16 L1936–1951 and L1976–1987. -/
public theorem comparisonGraphPullback (Ω : Domain d) (hd : 2 ≤ d)
    (p : Point d) {ρ : ℝ} (hρ : 0 < ρ) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (F : Point d → ℝ) (hF : Integrable F (surface Ω)) :
    let γ := dioGraphPoint p (Ω.normal p) E h
    let U := Metric.ball (0 : Point (d - 1)) ρ
    (∀ y ∈ boundary Ω, y ∉ γ '' U → F y = 0) →
    (∫ y, F y ∂surface Ω) = ∫ z in U, dioGraphJacobian h z * F (γ z) := by
  dsimp only
  intro hz
  let γ := dioGraphPoint p (Ω.normal p) E h
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let J := fun z => ENNReal.ofReal (dioGraphJacobian h z)
  let μ := (volume.restrict U).withDensity J
  have hγ : Continuous γ :=
    (continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)
  have hJ : Measurable J := by
    have hs : Continuous (fderiv ℝ h) := hg.2.2.1.continuous_fderiv (by simp)
    exact (Real.continuous_sqrt.comp (continuous_const.add (hs.norm.pow 2))).measurable.ennreal_ofReal
  have hJfin : ∀ z, J z < ⊤ := fun _ => ENNReal.ofReal_lt_top
  have hJr (z : Point (d - 1)) : (J z).toReal = dioGraphJacobian h z :=
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  have hmap : Measure.map γ μ = (surface Ω).restrict (γ '' U) :=
    GraphSurfaceArea.proof Ω.interior p (Ω.normal p) ρ E h hd hρ hg
  have hF' : Integrable F (Measure.map γ μ) := hmap.symm ▸ hF.mono_measure Measure.restrict_le_self
  have hout : ∀ᵐ y ∂surface Ω, y ∉ γ '' U → F y = 0 :=
    (ae_restrict_mem isClosed_frontier.measurableSet).mono fun y hy => hz y hy
  calc
    _ = ∫ y in γ '' U, F y ∂surface Ω := (setIntegral_eq_integral_of_ae_compl_eq_zero hout).symm
    _ = ∫ z, F (γ z) ∂μ := by
      rw [← hmap, integral_map hγ.measurable.aemeasurable hF'.aestronglyMeasurable]
    _ = _ := by
      rw [show μ = (volume.restrict U).withDensity J from rfl,
        integral_withDensity_eq_integral_toReal_smul hJ (ae_of_all _ hJfin)]
      simp only [hJr, smul_eq_mul]
      rfl

/-- A pullback without the graph Jacobian is bounded by the true surface
integral since the graph area density is at least one. SZ16 L1993–2017. -/
public theorem comparisonGraphMajorant (Ω : Domain d) (hd : 2 ≤ d)
    (p : Point d) {ρ : ℝ} (hρ : 0 < ρ) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (F : Point d → ℝ) (hF : Measurable F) (hi : Integrable F (surface Ω)) (hF0 : ∀ y, 0 ≤ F y) :
    let γ := dioGraphPoint p (Ω.normal p) E h
    let U := Metric.ball (0 : Point (d - 1)) ρ
    Integrable (F ∘ γ) (volume.restrict U) ∧
      (∫ z in U, F (γ z)) ≤ ∫ y, F y ∂surface Ω := by
  dsimp only
  let γ := dioGraphPoint p (Ω.normal p) E h
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let J := fun z => ENNReal.ofReal (dioGraphJacobian h z)
  let μ := (volume.restrict U).withDensity J
  have hγ : Continuous γ :=
    (continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)
  have hJ : ∀ z, 1 ≤ J z := by
    intro z
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    change 1 ≤ Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2)
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [sq_nonneg ‖fderiv ℝ h z‖]
  have hmap : Measure.map γ μ = (surface Ω).restrict (γ '' U) :=
    GraphSurfaceArea.proof Ω.interior p (Ω.normal p) ρ E h hd hρ hg
  have hle : volume.restrict U ≤ μ := by
    calc
      _ = (volume.restrict U).withDensity 1 := by simp
      _ ≤ μ := withDensity_mono (ae_of_all _ hJ)
  have hpush : Measure.map γ (volume.restrict U) ≤ surface Ω :=
    (Measure.map_mono hle hγ.measurable).trans (hmap ▸ Measure.restrict_le_self)
  have hi' := hi.mono_measure hpush
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hγ.measurable.aemeasurable).1 hi', ?_⟩
  calc
    _ = ∫ y, F y ∂Measure.map γ (volume.restrict U) := by
      rw [integral_map hγ.measurable.aemeasurable hF.aestronglyMeasurable]
    _ ≤ _ := integral_mono_measure hpush (ae_of_all _ hF0) hi

/-- Bound each plane pairing by a surface majorant after the graph
integration by parts. SZ16 L1982–2004. -/
public theorem comparisonGraphTerm {m : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    (p : Point d) {ρ : ℝ} (hρ : 0 < ρ) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (hg : BoundaryGraph Ω.interior p (Ω.normal p) ρ E h)
    (F : Point d → ℝ) (hF : Measurable F) (hi : Integrable F (surface Ω))
    (hF0 : ∀ y, 0 ≤ F y) (B : ℝ) (hB : 0 ≤ B)
    (S φ : Field (d - 1) m) (j : Fin (d - 1)) :
    let γ := dioGraphPoint p (Ω.normal p) E h
    let U := Metric.ball (0 : Point (d - 1)) ρ
    ContDiffOn ℝ ∞ S U → ContDiffOn ℝ ∞ φ U →
    tsupport φ ⊆ U → HasCompactSupport φ →
    (∀ z ∈ U, |inner ℝ (S z) (derivCoord j φ z)| ≤ B * F (γ z)) →
    |∫ z, inner ℝ (S z) (derivCoord j φ z)| ≤ B * ∫ y, F y ∂surface Ω := by
  dsimp only
  intro hS hφ hsub hc hb
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let γ := dioGraphPoint p (Ω.normal p) E h
  let b := fun z => inner ℝ (S z) (derivCoord j φ z)
  obtain ⟨_, hj, _⟩ := comparisonGraphIntegrationByParts Metric.isOpen_ball hS hφ hsub hc (basis j)
  obtain ⟨hi', hle⟩ := comparisonGraphMajorant Ω hd p hρ E h hg F hF hi hF0
  have hz (z : Point (d - 1)) (hz : z ∉ U) : b z = 0 := by
    simp [b, derivCoord, fderiv_of_notMem_tsupport ℝ (fun hz' => hz (hsub hz'))]
  change |∫ z, b z| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ z in U, |b z| := abs_integral_le_integral_abs
    _ ≤ ∫ z in U, B * F (γ z) := by
      exact integral_mono_ae hj.abs.integrableOn (hi'.const_mul B)
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hb)
    _ = B * ∫ z in U, F (γ z) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hB

/-- Euclidean gradient stack dominates directional derivatives in SZ16 L1788. -/
public theorem comparisonStackNorm {m : ℕ} (L : Point d →L[ℝ] Value m) (v : Point d) :
    ‖L v‖ ≤ ‖v‖ * ‖vec (fun (i, α) => L (basis i) α)‖ := by
  classical
  have hv : (∑ i, v i • basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  let g : Vec (Fin d × Fin m) := vec (fun (i, α) => L (basis i) α)
  change ‖L v‖ ^ 2 ≤ (‖v‖ * ‖g‖) ^ 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (L v),
    EuclideanSpace.real_norm_sq_eq v, EuclideanSpace.real_norm_sq_eq g,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hcoord : L v α = ∑ i, v i * L (basis i) α := by
    nth_rw 1 [← hv]
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hcoord]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end BoundaryLayers
