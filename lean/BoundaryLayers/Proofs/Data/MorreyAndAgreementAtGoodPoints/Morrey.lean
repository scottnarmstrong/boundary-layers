/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The smooth boundary embedding used at SZ17 L302–304, in the graph
coordinates of SZ17 L1125–1129. -/

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

private def segmentPoint {n : ℕ} (x y : Point n) (t : ℝ) :=
  t • y + (1 - t) • x

private theorem integral_segment_ball {n : ℕ} (x c : Point n) (r : ℝ) {t : ℝ} (ht : 0 < t)
    (g : Point n → ℝ) :
    (∫ y in ball c r, g (segmentPoint x y t)) =
      (t ^ n)⁻¹ * ∫ z in ball (segmentPoint x c t) (t * r), g z := by
  let b := (1 - t) • x
  let D := ball (segmentPoint x c t) (t * r)
  have hs (y : Point n) : segmentPoint x y t ∈ D ↔ y ∈ ball c r := by
    change dist (t • y + b) (t • c + b) < t * r ↔ dist y c < r
    rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht, mul_lt_mul_iff_right₀ ht]
  have he : (ball c r).indicator (fun y => g (segmentPoint x y t)) =
      fun y => D.indicator g (t • y + b) := by
    funext y
    change _ = D.indicator g (segmentPoint x y t)
    by_cases hy : y ∈ ball c r
    · rw [indicator_of_mem hy, indicator_of_mem ((hs y).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt (hs y).1 hy)]
  rw [← integral_indicator isOpen_ball.measurableSet, he,
    Measure.integral_comp_smul_of_nonneg volume (fun z => D.indicator g (z + b)) t (hR := ht.le),
    integral_add_right_eq_self, integral_indicator isOpen_ball.measurableSet,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]

private theorem integral_norm_bound {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p) {f : X → F}
    (hf : MemLp f (exponent p) μ) :
    (∫ z, ‖f z‖ ∂μ) ≤ μ.real univ ^ (1 - 1 / p) * normLp p μ f := by
  have hpow : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one (by linarith) |>.2 hp)
  have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ exponent p by exact_mod_cast ENNReal.ofReal_le_ofReal hp)
    hf.aestronglyMeasurable
  simp only [ENNReal.toReal_one, div_one, exponent, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at hnorm
  have hfin := ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ univ)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hfin) hnorm
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, ← toReal_eLpNorm]
  simpa only [normLp, ← toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.toReal_rpow,
    measureReal_def, exponent, mul_comm] using hreal

private theorem real_ball_scale {n : ℕ} (b c : Point n) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    volume.real (ball b (t * r)) = t ^ n * volume.real (ball c r) := by
  simp only [measureReal_def, Measure.addHaar_ball_mul_of_pos volume b ht, ENNReal.toReal_mul,
    finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofReal (pow_nonneg ht.le n),
    Measure.addHaar_ball_center volume c r]

private theorem segmentPoint_mem {n : ℕ} {c x y : Point n} {r t : ℝ}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) (ht : t ∈ Icc (0 : ℝ) 1) :
    segmentPoint x y t ∈ closedBall c r :=
  (convex_closedBall c r) hy hx ht.1 (sub_nonneg.mpr ht.2) (by ring)

private theorem segment_norm {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U : Set (Point n)} (hU : IsOpen U) {f : Point n → F}
    (hf : ContDiffOn ℝ 1 f U) {c x y : Point n} {r : ℝ}
    (hsub : closedBall c r ⊆ U) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖f y - f x‖ ≤ 2 * r * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (segmentPoint x y t)‖ := by
  have ha : Continuous (segmentPoint x y) := by unfold segmentPoint; fun_prop
  have hmap : MapsTo (segmentPoint x y) (Icc 0 1) U :=
    fun _ ht => hsub (segmentPoint_mem hx hy ht)
  have hdf := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp ha.continuousOn hmap
  let w := fun t => fderiv ℝ f (segmentPoint x y t) (y - x)
  have hw : ContinuousOn w (Icc 0 1) := hdf.clm_apply continuousOn_const
  have hd (t : ℝ) : HasDerivAt (segmentPoint x y) (y - x) t := by
    have he : segmentPoint x y = fun t : ℝ => t • (y - x) + x := by
      funext s
      simp only [segmentPoint, smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const (y - x) |>.add_const x
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hf.continuousOn.comp ha.continuousOn hmap)
    (fun t ht => ((hf.differentiableOn (by norm_num) _ (hmap (Ioo_subset_Icc_self ht))).differentiableAt
      (hU.mem_nhds (hmap (Ioo_subset_Icc_self ht)))).hasFDerivAt.comp_hasDerivAt t (hd t))
    (hw.intervalIntegrable_of_Icc zero_le_one)
  change (∫ t in 0..1, w t) = f (segmentPoint x y 1) - f (segmentPoint x y 0) at he
  simp only [segmentPoint, sub_self, sub_zero, zero_smul, one_smul, add_zero, zero_add] at he
  rw [← he, ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (hw.norm.intervalIntegrable_of_Icc zero_le_one)
      ((hdf.norm.const_mul _).intervalIntegrable_of_Icc zero_le_one) fun t _ => ?_)
  have hdist : ‖y - x‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x c, mem_closedBall.mp hx, mem_closedBall.mp hy]
  exact ((fderiv ℝ f _).le_opNorm _).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hdist (norm_nonneg (fderiv ℝ f _)))

private theorem lpNorm_restrict_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {U V : Set (Point n)} (hV : V ⊆ U) {p : ℝ} {f : Point n → F}
    (hf : MemLp f (exponent p) (volume.restrict U)) :
    normLp p (volume.restrict V) f ≤ normLp p (volume.restrict U) f := by
  simp only [normLp, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono hV le_rfl))

/-- Integrating the segment from a point in the closed ball to each point of the
ball gives an (L^1) oscillation estimate about the fixed point. -/
private theorem ball_mean_oscillation {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U : Set (Point n)} (hU : IsOpen U) {f : Point n → F}
    (hf : ContDiffOn ℝ 1 f U) {p r : ℝ} (hp : 1 ≤ p) (hn : (n : ℝ) < p) (hr : 0 < r)
    {c x : Point n} (hsub : closedBall c r ⊆ U) (hx : x ∈ closedBall c r)
    (hg : MemLp (fderiv ℝ f) (exponent p) (volume.restrict U)) :
    (∫ y in ball c r, ‖f y - f x‖) ≤
      2 * r * (volume.real (ball c r) ^ (1 - 1 / p) *
        normLp p (volume.restrict U) (fderiv ℝ f)) / (1 - n / p) := by
  let G := fun z => ‖fderiv ℝ f z‖
  let A := volume.real (ball c r) ^ (1 - 1 / p) * normLp p (volume.restrict U) (fderiv ℝ f)
  let e : ℝ := -(n : ℝ) / p
  have hp0 : 0 < p := by linarith
  have he : -1 < e := by dsimp [e]; rw [lt_div_iff₀ hp0]; linarith
  have hcont := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hj : Integrable (fun q : Point n × ℝ => G (segmentPoint x q.1 q.2))
      ((volume.restrict (ball c r)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    have hm : MapsTo (fun q : Point n × ℝ => segmentPoint x q.1 q.2)
        (closedBall c r ×ˢ Icc 0 1) U :=
      fun _ hq => hsub (segmentPoint_mem hx hq.1 hq.2)
    have hc : Continuous (fun q : Point n × ℝ => segmentPoint x q.1 q.2) := by
      unfold segmentPoint
      fun_prop
    exact ((hcont.norm.comp hc.continuousOn hm).integrableOn_compact
      ((isCompact_closedBall c r).prod isCompact_Icc)).mono_set
        (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have ht (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫ y in ball c r, G (segmentPoint x y t)) ≤ A * t ^ e := by
    let b := segmentPoint x c t
    let D := ball b (t * r)
    have hDU : D ⊆ U := by
      intro z hz
      let y := t⁻¹ • (z - (1 - t) • x)
      have hyz : segmentPoint x y t = z := by
        simp [segmentPoint, y, smul_smul, mul_inv_cancel₀ ht.1.ne']
      have hyb : y ∈ ball c r := by
        have hd : dist (segmentPoint x y t) b = t * dist y c := by
          simp [segmentPoint, b, dist_smul₀, Real.norm_of_nonneg ht.1.le]
        rw [hyz] at hd
        have hz' : dist z b < t * r := hz
        rw [hd, mul_lt_mul_iff_right₀ ht.1] at hz'
        exact hz'
      rw [← hyz]
      exact hsub (segmentPoint_mem hx (ball_subset_closedBall hyb) ⟨ht.1.le, ht.2⟩)
    let : IsFiniteMeasure (volume.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hl := integral_norm_bound hp (hg.mono_measure (Measure.restrict_mono hDU le_rfl))
    rw [measureReal_restrict_apply_univ] at hl
    rw [integral_segment_ball x c r ht.1]
    calc
      _ ≤ (t ^ n)⁻¹ * (volume.real D ^ (1 - 1 / p) *
          normLp p (volume.restrict U) (fderiv ℝ f)) :=
        mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left
          (lpNorm_restrict_le hDU hg) (Real.rpow_nonneg ENNReal.toReal_nonneg _))) (inv_nonneg.mpr (pow_nonneg ht.1.le _))
      _ = A * t ^ e := by
        rw [show volume.real D = t ^ n * volume.real (ball c r) from real_ball_scale b c r ht.1,
          Real.mul_rpow (pow_nonneg ht.1.le n) (show 0 ≤ volume.real (ball c r) from ENNReal.toReal_nonneg),
          ← Real.rpow_natCast_mul ht.1.le, ← Real.rpow_natCast,
          ← Real.rpow_neg ht.1.le]
        dsimp [A]
        calc
          _ = (volume.real (ball c r) ^ (1 - 1 / p) * normLp p (volume.restrict U) (fderiv ℝ f)) *
              (t ^ (-(n : ℝ)) * t ^ ((n : ℝ) * (1 - 1 / p))) := by ring
          _ = _ := by rw [← Real.rpow_add ht.1]; congr 2; dsimp [e]; ring
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ e) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' he
  have hi : IntegrableOn (fun y => ‖f y - f x‖) (ball c r) :=
    ((hf.continuousOn.mono hsub).sub continuousOn_const).norm.integrableOn_compact
      (isCompact_closedBall c r) |>.mono_set ball_subset_closedBall
  calc
    _ ≤ ∫ y in ball c r, (2 * r) * ∫ t in Ioc (0 : ℝ) 1, G (segmentPoint x y t) := by
      apply integral_mono_ae hi (hj.integral_prod_left.const_mul _)
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      exact segment_norm hU hf hsub hx (ball_subset_closedBall hy)
    _ = (2 * r) * ∫ t in Ioc (0 : ℝ) 1, ∫ y in ball c r, G (segmentPoint x y t) := by
      rw [integral_const_mul, integral_integral_swap hj]
    _ ≤ (2 * r) * ∫ t in Ioc (0 : ℝ) 1, A * t ^ e := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono_ae hj.swap.integral_prod_left (hpow.1.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
      exact ht t h
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl he)]
      have he' : 0 < e + 1 := by linarith
      rw [Real.one_rpow, Real.zero_rpow he'.ne', sub_zero]
      dsimp [e, A]
      ring

private theorem ball_mass_pos {n : ℕ} (c : Point n) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball c r) :=
  ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne

private theorem ball_mean_bound {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U : Set (Point n)} (hU : IsOpen U) {f : Point n → F}
    (hf : ContDiffOn ℝ 1 f U) {p r : ℝ} (hp : 1 ≤ p) (hn : (n : ℝ) < p) (hr : 0 < r)
    {c x : Point n} (hsub : closedBall c r ⊆ U) (hx : x ∈ closedBall c r)
    (hg : MemLp (fderiv ℝ f) (exponent p) (volume.restrict U)) :
    (∫ y in ball c r, ‖f y - f x‖) / volume.real (ball c r) ≤
      (2 / (1 - n / p) * volume.real (ball (0 : Point n) 1) ^ (-1 / p)) *
        r ^ (1 - n / p) * normLp p (volume.restrict U) (fderiv ℝ f) := by
  let m := volume.real (ball c r)
  have hm : 0 < m := ball_mass_pos c hr
  have ha : m ^ (1 - 1 / p) / m = m ^ (-1 / p) := by
    calc
      _ = m ^ (1 - 1 / p) / m ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hm]; congr 1; ring
  have hs : m = r ^ n * volume.real (ball (0 : Point n) 1) := by
    simpa only [m, mul_one] using real_ball_scale c 0 1 hr
  have hb : r * m ^ (-1 / p) =
      volume.real (ball (0 : Point n) 1) ^ (-1 / p) * r ^ (1 - n / p) := by
    rw [hs, Real.mul_rpow (pow_nonneg hr.le n) (show 0 ≤ volume.real (ball (0 : Point n) 1) from ENNReal.toReal_nonneg),
      ← Real.rpow_natCast_mul hr.le]
    calc
      _ = volume.real (ball (0 : Point n) 1) ^ (-1 / p) *
          (r ^ (1 : ℝ) * r ^ ((n : ℝ) * (-1 / p))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hr]; congr 2; ring
  refine (div_le_div_of_nonneg_right (ball_mean_oscillation hU hf hp hn hr hsub hx hg) hm.le).trans_eq ?_
  change _ / m = _
  calc
    _ = (2 / (1 - n / p)) * (r * (m ^ (1 - 1 / p) / m)) *
        normLp p (volume.restrict U) (fderiv ℝ f) := by ring
    _ = _ := by rw [ha, hb]; ring

private theorem compare_through_ball {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Point n → F} {c x y : Point n} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall c r)) :
    ‖f x - f y‖ ≤
      (∫ w in ball c r, ‖f w - f x‖) / volume.real (ball c r) +
      (∫ w in ball c r, ‖f w - f y‖) / volume.real (ball c r) := by
  let : IsFiniteMeasure (volume.restrict (ball c r)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfi (z : Point n) : IntegrableOn (fun w => ‖f w - f z‖) (ball c r) :=
    ((hf.sub continuousOn_const).norm.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  have h := integral_mono (integrable_const (μ := volume.restrict (ball c r)) ‖f x - f y‖)
    ((hfi x).add (hfi y)) (fun w => by
      change ‖f x - f y‖ ≤ ‖f w - f x‖ + ‖f w - f y‖
      rw [norm_sub_rev (f w) (f x)]
      exact (by simpa only [dist_eq_norm] using dist_triangle (f x) (f w) (f y)))
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h
  have he := integral_add (hfi x) (hfi y)
  rw [← add_div, le_div_iff₀ (ball_mass_pos c hr), mul_comm, ← he]
  exact h

private theorem norm_through_ball {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Point n → F} {c x : Point n} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall c r)) :
    ‖f x‖ ≤
      (∫ w in ball c r, ‖f w - f x‖) / volume.real (ball c r) +
      (∫ w in ball c r, ‖f w‖) / volume.real (ball c r) := by
  let : IsFiniteMeasure (volume.restrict (ball c r)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hd : IntegrableOn (fun w => ‖f w - f x‖) (ball c r) :=
    ((hf.sub continuousOn_const).norm.integrableOn_compact
    (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hi : IntegrableOn (fun w => ‖f w‖) (ball c r) :=
    (hf.norm.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hp (w : Point n) : ‖f x‖ ≤ ‖f w - f x‖ + ‖f w‖ := by
    rw [norm_sub_rev]
    simpa only [sub_add_cancel] using norm_add_le (f x - f w) (f w)
  have h := integral_mono (integrable_const (μ := volume.restrict (ball c r)) ‖f x‖)
    (hd.add hi) hp
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h
  rw [← add_div, le_div_iff₀ (ball_mass_pos c hr), mul_comm, ← integral_add hd hi]
  exact h

private def graphMap {d : ℕ} (x ν : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (z : Point (d - 1)) := x + E z - h z • ν

private theorem graph_boundary {d : ℕ} {D : Set (Point d)} {x ν : Point d} {ρ : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen D) (hρ : 0 < ρ) (hg : BoundaryGraph D x ν ρ E h) :
    MapsTo (graphMap x ν E h) (ball 0 ρ) (frontier D) := by
  intro z hz
  have hh := abs_lt.mp (hg.2.2.2.2.2.1 z hz)
  exact (graph_frontier hD hρ hg hz (t := h z) ⟨by linarith [hh.1], by linarith [hh.2]⟩).2 rfl

private theorem graph_coordinates {d : ℕ} {D : Set (Point d)} {x ν : Point d} {ρ : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen D) (hρ : 0 < ρ) (hg : BoundaryGraph D x ν ρ E h)
    {y : Point d} (hy : y ∈ frontier D) (hxy : dist y x < ρ) :
    ∃ z, y = graphMap x ν E h z ∧ ‖z‖ ≤ dist y x := by
  let e := inwardChart x ν E hg.1 hg.2.1
  obtain ⟨⟨z, t⟩, he⟩ := e.surjective y
  have hy' : y = x + E z - t • ν := he.symm.trans (inwardChart_apply _ _ _ _ _ _ _)
  have hzperp : inner ℝ (E z) ν = 0 := by
    have hz : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
    change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hz
    rwa [hg.2.1] at hz
  have hsq : dist y x ^ 2 = ‖z‖ ^ 2 + ‖t‖ ^ 2 := by
    rw [dist_eq_norm, hy', show x + E z - t • ν - x = E z - t • ν by abel,
      norm_sub_sq_real, real_inner_smul_right, hzperp, mul_zero, mul_zero, sub_zero,
      norm_smul, hg.1, mul_one, E.norm_map]
  have hz : ‖z‖ ≤ dist y x := by nlinarith [norm_nonneg z, dist_nonneg (x := y) (y := x), sq_nonneg ‖t‖]
  have ht : ‖t‖ ≤ dist y x := by nlinarith [norm_nonneg t, dist_nonneg (x := y) (y := x), sq_nonneg ‖z‖]
  have hh := (graph_frontier hD hρ hg (mem_ball_zero_iff.2 (hz.trans_lt hxy))
    (abs_lt.mp ((Real.norm_eq_abs t ▸ ht).trans_lt hxy))).1 (hy' ▸ hy)
  exact ⟨z, by simpa only [graphMap, hh] using hy', hz⟩

private theorem chart_measure_le {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    {x : Point d} {ρ : ℝ} (hρ : 0 < ρ) {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ} (hg : BoundaryGraph Ω.interior x (Ω.normal x) ρ E h) :
    Measure.map (graphMap x (Ω.normal x) E h) (volume.restrict (ball 0 ρ)) ≤ surface Ω := by
  let Γ := graphMap x (Ω.normal x) E h
  let μ : Measure (Point (d - 1)) := volume.restrict (ball 0 ρ)
  let J := fun z : Point (d - 1) => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
  have hΓ : Measurable Γ := by
    change Measurable (fun z => x + E z - h z • Ω.normal x)
    exact ((continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)).measurable
  have hJ : ∀ᵐ z ∂μ, (1 : ℝ≥0∞) ≤ J z := by
    refine ae_of_all _ fun z => ?_
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖fderiv ℝ h z‖])
  have hle : μ ≤ μ.withDensity J := (withDensity_one (μ := μ)).symm.le.trans (withDensity_mono hJ)
  have harea : Measure.map Γ (μ.withDensity J) = (surface Ω).restrict (Γ '' ball 0 ρ) :=
    GraphSurfaceArea.proof Ω.interior x (Ω.normal x) ρ E h hd hρ hg
  exact (Measure.map_mono hle hΓ).trans (harea ▸ Measure.restrict_le_self)

private theorem chart_pullback {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] {μ : Measure X} {ν : Measure Y} {Γ : X → Y} {f : Y → F}
    {p : ℝ} (hΓ : Measurable Γ) (hmap : Measure.map Γ μ ≤ ν) (hf : MemLp f (exponent p) ν) :
    LpBound p μ (f ∘ Γ) (normLp p ν f) := by
  have hf' := hf.mono_measure hmap
  refine ⟨hf'.comp_of_map hΓ.aemeasurable, ?_⟩
  simp only [normLp, ← toReal_eLpNorm, ← eLpNorm_map_measure hf'.aestronglyMeasurable hΓ.aemeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hmap)

private theorem tangent_deriv {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (v : Point d → Vec ι) (x w : Point d) (hw : inner ℝ (Ω.normal x) w = 0) :
    ‖fderiv ℝ v x w‖ ≤ ‖dataClassicalTangent Ω v x‖ * ‖w‖ := by
  classical
  let T := fderiv ℝ v x
  let n := Ω.normal x
  let P : Point d →L[ℝ] Point d := ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n
  have hP (z : Point d) : P z = project n z := rfl
  have hb : (∑ i, w i • basis i) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  have hw' : (∑ i, w i • project n (basis i)) = w := by
    simp only [← hP, ← map_smul, ← map_sum, hb]
    simp [hP, project, n, hw]
  have hcoord (a : ι) : T w a = ∑ i, w i * (T (project n (basis i))) a := by
    nth_rw 1 [← hw']
    simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖T w‖ ^ 2 ≤ (‖dataClassicalTangent Ω v x‖ * ‖w‖) ^ 2
  rw [mul_comm, mul_pow, EuclideanSpace.real_norm_sq_eq (T w),
    EuclideanSpace.real_norm_sq_eq w, EuclideanSpace.real_norm_sq_eq (dataClassicalTangent Ω v x),
    Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [hcoord]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem graph_derivative {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (hD : IsOpen Ω.interior)
    (hs : ∀ y ∈ boundary Ω, ‖Ω.normal y‖ = 1 ∧
      Ω.interior ⊆ halfSpace (Ω.normal y) (inner ℝ y (Ω.normal y)))
    {x : Point d} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior x (Ω.normal x) ρ E h)
    (hder : ∀ z ∈ ball 0 ρ, ‖fderiv ℝ h z‖ ≤ M)
    {u : Point d → Vec ι} (hu : SmoothNear (boundary Ω) u) :
    let Γ := graphMap x (Ω.normal x) E h
    ContDiffOn ℝ 1 (u ∘ Γ) (ball 0 ρ) ∧
      ∀ z ∈ ball 0 ρ, ‖fderiv ℝ (u ∘ Γ) z‖ ≤ (1 + M) * ‖dataClassicalTangent Ω u (Γ z)‖ := by
  intro Γ
  obtain ⟨V, hV, hsub, huV⟩ := hu
  have hgV : MapsTo Γ (ball 0 ρ) V := (graph_boundary hD hρ hg).mono subset_rfl hsub
  have hΓ : ContDiff ℝ ∞ Γ :=
    (contDiff_const.add E.toContinuousLinearMap.contDiff).sub (hg.2.2.1.smul contDiff_const)
  refine ⟨(huV.comp hΓ.contDiffOn hgV).of_le (by simp), fun z hz => ?_⟩
  let T := E.toContinuousLinearMap - (fderiv ℝ h z).smulRight (Ω.normal x)
  have hT : HasFDerivAt Γ T z :=
    (E.toContinuousLinearMap.hasFDerivAt.const_add x).sub
      (((hg.2.2.1.differentiable (by simp) z).hasFDerivAt).smul_const (Ω.normal x))
  have hu' := (huV.contDiffAt (hV.mem_nhds (hgV hz))).differentiableAt (by simp)
  rw [(hu'.hasFDerivAt.comp z hT).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hTw : T w = E w - fderiv ℝ h z w • Ω.normal x := rfl
  have htan : inner ℝ (Ω.normal (Γ z)) (T w) = 0 := by
    have hnorm := graph_normal hD hρ hg hs hz w (fderiv ℝ h z w)
    change _ * inner ℝ (T w) (Ω.normal (Γ z)) = _ at hnorm
    rw [sub_self] at hnorm
    have hpos : 0 < Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2) := by positivity
    rw [real_inner_comm (T w) (Ω.normal (Γ z))]
    exact (mul_eq_zero.mp hnorm).resolve_left hpos.ne'
  have hnorm : ‖T w‖ ≤ (1 + M) * ‖w‖ := by
    rw [hTw]
    calc
      _ ≤ ‖E w‖ + ‖fderiv ℝ h z w • Ω.normal x‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + M * ‖w‖ := by
        rw [E.norm_map, norm_smul, hg.1, mul_one]
        exact add_le_add (le_refl _) (((fderiv ℝ h z).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hder z hz) (norm_nonneg _)))
      _ = _ := by ring
  exact (tangent_deriv Ω u (Γ z) (T w) htan).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (by ring))

private theorem surface_finite {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    (hc : InDomainClass Ω Ω.interior Ω.normal) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨R, hR, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hupper⟩ := DomainSurfaceBall.proof Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] ball 0 R :=
    (ae_restrict_mem isClosed_frontier.measurableSet : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω).mono
      fun _ hx _ => hsub hx
  exact ⟨(measure_mono_ae hcover).trans_lt
    ((hupper Ω.interior Ω.normal hc 0 R hR).trans_lt ENNReal.ofReal_lt_top)⟩

private theorem boundary_memLp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (Ω : Domain d) [IsFiniteMeasure (surface Ω)] {u : Point d → F}
    (hu : ContinuousOn u (boundary Ω)) (p : ℝ) : MemLp u (exponent p) (surface Ω) := by
  have hK : IsCompact (boundary Ω) :=
    (Ω.bounded.closure.subset frontier_subset_closure).isCompact_closure.of_isClosed_subset
      isClosed_frontier subset_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable isClosed_frontier.measurableSet) C
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono hC)

private theorem tangent_continuous {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    {u : Point d → Vec ι} (hu : SmoothNear (boundary Ω) u) :
    ContinuousOn (dataClassicalTangent Ω u) (boundary Ω) := by
  obtain ⟨U, hU, hsub, hsm⟩ := hu
  obtain ⟨V, _, hv, hn⟩ := Ω.smoothNormal
  have hnormal := hn.continuousOn.mono hv
  have hd := (hsm.continuousOn_fderiv_of_isOpen hU (by simp : 1 ≤ (∞ : ℕ∞ω))).mono hsub
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  rintro ⟨i, j⟩
  have hinner := hnormal.inner (𝕜 := ℝ) (continuousOn_const (c := basis j))
  exact (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp_continuousOn
    (hd.clm_apply (continuousOn_const.sub (hinner.smul hnormal)))

private theorem chart_grad_lp {n d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    {Γ : Point n → Point d} {U : Set (Point n)} (hU : IsOpen U)
    (hΓ : Measurable Γ) (hmap : Measure.map Γ (volume.restrict U) ≤ surface Ω)
    {u : Point d → Vec ι} {p M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiffOn ℝ 1 (u ∘ Γ) U)
    (hder : ∀ z ∈ U, ‖fderiv ℝ (u ∘ Γ) z‖ ≤ (1 + M) * ‖dataClassicalTangent Ω u (Γ z)‖)
    (htan : MemLp (dataClassicalTangent Ω u) (exponent p) (surface Ω)) :
    LpBound p (volume.restrict U) (fderiv ℝ (u ∘ Γ))
      ((1 + M) * normLp p (surface Ω) (dataClassicalTangent Ω u)) := by
  have hpull := chart_pullback hΓ hmap htan
  have hm : AEStronglyMeasurable (fderiv ℝ (u ∘ Γ)) (volume.restrict U) :=
    (hcd.continuousOn_fderiv_of_isOpen hU le_rfl).aestronglyMeasurable hU.measurableSet
  let g := (1 + M) • (dataClassicalTangent Ω u ∘ Γ)
  have hg : MemLp g (exponent p) (volume.restrict U) := hpull.1.const_smul (1 + M)
  have hle : ∀ᵐ z ∂volume.restrict U, ‖fderiv ℝ (u ∘ Γ) z‖ ≤ ‖g z‖ :=
    (ae_restrict_mem hU.measurableSet).mono fun z hz => by
      simpa only [g, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + M),
        Function.comp_apply] using hder z hz
  have he := eLpNorm_mono_ae hm hle (p := exponent p)
  have hmLp : MemLp (fderiv ℝ (u ∘ Γ)) (exponent p) (volume.restrict U) :=
    he.trans_lt hg.eLpNorm_lt_top
  refine And.intro hmLp ?_
  calc
    _ ≤ normLp p (volume.restrict U) g := ENNReal.toReal_mono hg.eLpNorm_ne_top he
    _ = (1 + M) * normLp p (volume.restrict U) (dataClassicalTangent Ω u ∘ Γ) := by
      simp only [normLp, g, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + M)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpull.2 (by linarith)

private theorem centered_chart_estimates {n : ℕ} {ι : Type*} [Fintype ι]
    {p ρ : ℝ} (hp : 1 ≤ p) (hn : (n : ℝ) < p) (hρ : 0 < ρ) :
    let a : ℝ := 1 - n / p
    let R := ρ / 2
    let K := 2 / a * volume.real (ball (0 : Point n) 1) ^ (-1 / p)
    let L := volume.real (ball (0 : Point n) R) ^ (-1 / p)
    ∀ f : Point n → Vec ι, ContDiffOn ℝ 1 f (ball 0 ρ) →
      ∀ A G : ℝ, LpBound p (volume.restrict (ball 0 ρ)) f A →
        LpBound p (volume.restrict (ball 0 ρ)) (fderiv ℝ f) G →
        ‖f 0‖ ≤ L * A + K * R ^ a * G ∧
        ∀ z : Point n, ‖z‖ < R → ‖f 0 - f z‖ ≤ (2 * K) * ‖z‖ ^ a * G := by
  intro a R K L f hf A G hA hG
  have ha : 0 < a := by dsimp [a]; exact sub_pos.mpr ((div_lt_one (by linarith)).2 hn)
  have hR : 0 < R := half_pos hρ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hsub {r : ℝ} (hr : r < ρ) : closedBall (0 : Point n) r ⊆ ball 0 ρ :=
    closedBall_subset_ball hr
  have hnR : R < ρ := by dsimp [R]; linarith
  have hmean {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) {z : Point n} (hz : z ∈ closedBall 0 r) :
      (∫ w in ball 0 r, ‖f w - f z‖) / volume.real (ball (0 : Point n) r) ≤ K * r ^ a * G :=
    (ball_mean_bound isOpen_ball hf hp hn hr (hsub hrρ) hz hG.1).trans
      (mul_le_mul_of_nonneg_left hG.2 (mul_nonneg hK (Real.rpow_nonneg hr.le _)))
  have zero_mem {r : ℝ} (hr : 0 ≤ r) : (0 : Point n) ∈ closedBall 0 r := mem_closedBall_self hr
  constructor
  · let V := ball (0 : Point n) R
    let μ := volume.restrict V
    let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hVu : V ⊆ ball 0 ρ := ball_subset_ball hnR.le
    have hb := integral_norm_bound hp (hA.1.mono_measure (Measure.restrict_mono hVu le_rfl))
    rw [measureReal_restrict_apply_univ] at hb
    have hm : 0 < volume.real V := ball_mass_pos 0 hR
    have hnorm : (∫ w in V, ‖f w‖) / volume.real V ≤ L * A := by
      refine (div_le_div_of_nonneg_right hb hm.le).trans ?_
      have he : volume.real V ^ (1 - 1 / p) / volume.real V = L := by
        dsimp [L, V]
        calc
          _ = volume.real (ball (0 : Point n) R) ^ (1 - 1 / p) /
              volume.real (ball (0 : Point n) R) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hm]; congr 1; ring
      rw [mul_div_right_comm, he]
      exact mul_le_mul_of_nonneg_left ((lpNorm_restrict_le hVu hA.1).trans hA.2) hL
    exact (norm_through_ball hR (hf.continuousOn.mono (hsub hnR))).trans
      ((add_le_add (hmean hR hnR (zero_mem hR.le)) hnorm).trans_eq (add_comm _ _))
  · intro z hz
    by_cases hzero : z = 0
    · subst z
      have : 0 ≤ G := lpNorm_nonneg.trans hG.2
      simp only [sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)) this
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hzero
    have hrρ := hz.trans hnR
    refine (compare_through_ball hr (hf.continuousOn.mono (hsub hrρ))).trans ?_
    have hzball : z ∈ closedBall 0 ‖z‖ := by rw [mem_closedBall, dist_zero_right]
    exact (add_le_add (hmean hr hrρ (zero_mem hr.le)) (hmean hr hrρ hzball)).trans_eq (by ring)

/-- The pointwise Morrey estimate on the smooth boundary, SZ17 L302–304. -/
public theorem DataSmoothMorrey.proof : DataSmoothMorrey.Stmt := by
  intro d Ω hd ι _ p hp hdp
  let n := d - 1
  have hn : (n : ℝ) = (d : ℝ) - 1 := by simp [n, Nat.cast_sub (show 1 ≤ d by omega)]
  have hnp : (n : ℝ) < p := hn.trans_lt hdp
  have hp' : 1 ≤ p := by linarith
  have hc : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨hD, _, _, _, hs, _⟩ := DomainClassBasic.proof Ω Ω.interior Ω.normal hd hc
  obtain ⟨ρ, M, hρ, _, hM, hcharts⟩ := DomainClassCharts.proof Ω hd
  let : IsFiniteMeasure (surface Ω) := surface_finite Ω hd hc
  let a : ℝ := 1 - n / p
  let R := ρ / 2
  let K := 2 / a * volume.real (ball (0 : Point n) 1) ^ (-1 / p)
  let L := volume.real (ball (0 : Point n) R) ^ (-1 / p)
  let P := 2 * K * (1 + M 1)
  let S := L + K * R ^ a * (1 + M 1)
  have ha : 0 < a := by dsimp [a]; exact sub_pos.mpr ((div_lt_one (by linarith)).2 hnp)
  have hR : 0 < R := half_pos hρ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; have := hM 1; positivity
  have hS : 0 ≤ S := by dsimp [S]; have := hM 1; positivity
  refine ⟨1 + P + 2 * S * (R ^ a)⁻¹, by positivity, fun u hu => ?_⟩
  have huc : ContinuousOn u (boundary Ω) := by
    obtain ⟨V, _, hV, hsm⟩ := hu
    exact hsm.continuousOn.mono hV
  have huLp := boundary_memLp Ω huc p
  have htLp := boundary_memLp Ω (tangent_continuous Ω hu) p
  refine ⟨huLp, htLp, ?_⟩
  let A := normLp p (surface Ω) u
  let G := normLp p (surface Ω) (dataClassicalTangent Ω u)
  have hA : 0 ≤ A := lpNorm_nonneg
  have hG : 0 ≤ G := lpNorm_nonneg
  have hloc (x : Point d) (hx : x ∈ boundary Ω) :
      ‖u x‖ ≤ S * (A + G) ∧ ∀ y ∈ boundary Ω, dist y x < R →
        ‖u x - u y‖ ≤ P * dist y x ^ a * G := by
    obtain ⟨E, h, hg, hder⟩ := hcharts Ω.interior Ω.normal hc x hx
    let Γ := graphMap x (Ω.normal x) E h
    have hΓ : Measurable Γ := by
      change Measurable (fun z => x + E z - h z • Ω.normal x)
      exact ((continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)).measurable
    have hmap := chart_measure_le Ω hd hρ hg
    have hder' : ∀ z ∈ ball 0 ρ, ‖fderiv ℝ h z‖ ≤ M 1 := by
      simpa only [norm_iteratedFDeriv_one] using hder 1
    obtain ⟨hcd, hgrad⟩ := graph_derivative Ω hD hs hρ (hM 1) hg hder' hu
    have hΓ0 : Γ 0 = x := by simp [Γ, graphMap, hg.2.2.2.1]
    obtain ⟨hval, hdiff⟩ := centered_chart_estimates hp' hnp hρ (u ∘ Γ) hcd A
      ((1 + M 1) * G) (chart_pullback hΓ hmap huLp)
      (chart_grad_lp Ω isOpen_ball hΓ hmap (hM 1) hcd hgrad htLp)
    refine ⟨?_, fun y hy hyR => ?_⟩
    · have hval' : ‖u x‖ ≤ L * A + K * R ^ a * ((1 + M 1) * G) := by
        simpa only [Function.comp_apply, hΓ0] using hval
      exact hval'.trans (by
        dsimp [S]
        nlinarith [mul_nonneg hL hG, mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hR.le a))
          (mul_nonneg (show 0 ≤ 1 + M 1 by linarith [hM 1]) hA)])
    · obtain ⟨z, hyz, hz⟩ := graph_coordinates hD hρ hg hy (hyR.trans (by dsimp [R]; linarith))
      have hdiff' : ‖u x - u y‖ ≤ (2 * K) * ‖z‖ ^ a * ((1 + M 1) * G) := by
        rw [hyz]
        simpa only [Function.comp_apply, hΓ0] using hdiff z (hz.trans_lt hyR)
      calc
        _ ≤ (2 * K) * dist y x ^ a * ((1 + M 1) * G) := hdiff'.trans (by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hz ha.le) (by positivity))
            (mul_nonneg (by linarith [hM 1]) hG))
        _ = _ := by dsimp [P]; ring
  intro x hx y hy
  rw [← hn]
  change ‖u x - u y‖ ≤ (1 + P + 2 * S * (R ^ a)⁻¹) * (A + G) * dist x y ^ a
  by_cases hxy : dist y x < R
  · have h := (hloc x hx).2 y hy hxy
    rw [dist_comm y x] at h
    exact h.trans (by
      have hpow := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) a
      have hC : P ≤ 1 + P + 2 * S * (R ^ a)⁻¹ := by
        linarith [mul_nonneg (mul_nonneg zero_le_two hS) (inv_nonneg.mpr (Real.rpow_nonneg hR.le a))]
      calc
        _ = P * G * dist x y ^ a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hC (le_add_of_nonneg_left hA) hG (by positivity)) hpow)
  · have hpw := Real.rpow_le_rpow hR.le (le_of_not_gt hxy) ha.le
    rw [dist_comm y x] at hpw
    have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
    calc
      _ ≤ ‖u x‖ + ‖u y‖ := norm_sub_le _ _
      _ ≤ S * (A + G) + S * (A + G) := add_le_add (hloc x hx).1 (hloc y hy).1
      _ = (2 * S * (R ^ a)⁻¹) * (A + G) * R ^ a := by field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hA hG))
        hpw hRa.le (by positivity)

end BoundaryLayers
