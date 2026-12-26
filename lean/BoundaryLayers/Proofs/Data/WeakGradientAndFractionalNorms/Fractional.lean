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
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! The surface-dimensional Slobodeckij estimate for AKMP L1700–1707,
L1783–1801 and SZ16 L357–364. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

private theorem segment_estimate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} {f : E → F} {g : E → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball 0 r)) (hg : ContinuousOn g (ball 0 r))
    (hg₀ : ∀ z ∈ ball 0 r, 0 ≤ g z)
    (hfg : ∀ z ∈ ball 0 r, ‖fderiv ℝ f z‖ ≤ g z)
    {x h : E} (hx : x ∈ ball 0 r) (hy : x + h ∈ ball 0 r) :
    ENNReal.ofReal ‖f (x + h) - f x‖ ≤
      ENNReal.ofReal ‖h‖ * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (x + t • h)) := by
  let z := fun t : ℝ => x + t • h
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hzmem : MapsTo z (Icc (0 : ℝ) 1) (ball 0 r) := by
    intro t ht
    have hm := (convex_ball (0 : E) r) hx hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    convert hm using 1
    dsimp [z]
    rw [sub_smul, one_smul, smul_add]
    abel
  have hcont := hf.continuousOn.comp hz.continuousOn hzmem
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (f ∘ z) (fderiv ℝ f (z t) h) t := by
    have hft := (hf.contDiffAt (isOpen_ball.mem_nhds (hzmem (Ioo_subset_Icc_self ht)))).differentiableAt
      (by simp)
    apply hft.hasFDerivAt.comp_hasDerivAt t
    simpa only [z, id_eq, one_smul] using (((hasDerivAt_id t).smul_const h).const_add x)
  have hgc := hg.comp hz.continuousOn hzmem
  have hgi := hgc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hfbound := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one hcont
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by
      rw [(hd t ht).deriv]
      exact ((fderiv ℝ f (z t)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (hfg _ (hzmem (Ioo_subset_Icc_self ht))) (norm_nonneg _)))
    (hgi.mul_const ‖h‖)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const] at hfbound
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (g ∘ z) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hg₀ _ (hzmem (Ioc_subset_Icc_self ht))
  change ENNReal.ofReal _ ≤ ENNReal.ofReal ‖h‖ * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((g ∘ z) t)
  rw [← ofReal_integral_eq_lintegral_ofReal hgi.1 hnonneg]
  simpa [z, Function.comp_def, mul_comm, ENNReal.ofReal_mul (norm_nonneg h)] using
    ENNReal.ofReal_le_ofReal hfbound

private theorem radial_integral_finite {k : ℕ} (hk : 1 ≤ k) {s r : ℝ} (hs : s < 1) :
    (∫⁻ h : Point k in ball 0 r, ENNReal.ofReal (‖h‖ ^ (1 - ((k : ℝ) + s)))) < ⊤ := by
  let a := (k : ℝ) + s - 1
  have hpow : -a = 1 - ((k : ℝ) + s) := by dsimp [a]; ring
  rw [← hpow]
  have hdim : Module.finrank ℝ (Point k) = k := by simp [Point]
  have hm : Measurable (fun h : Point k => ‖h‖ ^ (-a)) := by fun_prop
  have hi : IntegrableOn (fun h : Point k => ‖h‖ ^ (-a)) (ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (by simpa only [hdim] using hk) (C := 1) (α := a) ?_ ?_ hm.aestronglyMeasurable
    · rw [hdim]
      dsimp [a]
      linarith
    · exact ae_of_all _ fun h => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  have hfin := hi.hasFiniteIntegral
  unfold HasFiniteIntegral at hfin
  convert hfin using 3
  exact (Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)).symm

section BallEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private theorem setLIntegral_segment {r : ℝ} (h : E)
    {g : E → ℝ} (hg : Measurable g) :
    (∫⁻ x in {x | x ∈ ball 0 r ∧ x + h ∈ ball 0 r},
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (x + t • h))) ≤
      ∫⁻ x in ball 0 r, ENNReal.ofReal (g x) := by
  let S := {x : E | x ∈ ball 0 r ∧ x + h ∈ ball 0 r}
  let T := Ioc (0 : ℝ) 1
  have hm : Measurable (fun p : E × ℝ => ENNReal.ofReal (g (p.1 + p.2 • h))) := by
    fun_prop
  change (∫⁻ x in S, ∫⁻ t in T, ENNReal.ofReal (g (x + t • h))) ≤ _
  have hm' : AEMeasurable (Function.uncurry (fun (x : E) (t : ℝ) =>
      ENNReal.ofReal (g (x + t • h)))) ((volume.restrict S).prod (volume.restrict T)) :=
    hm.aemeasurable
  rw [lintegral_lintegral_swap hm']
  calc
    _ ≤ ∫⁻ _ in T, ∫⁻ x in ball 0 r, ENNReal.ofReal (g x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := Ioc_subset_Icc_self ht
      have H : ∀ x ∈ S, x + t • h ∈ ball (0 : E) r := by
        rintro x ⟨hx, hy⟩
        have hh := (convex_ball (0 : E) r) hx hy (sub_nonneg.mpr ht'.2) ht'.1
          (sub_add_cancel 1 t)
        convert hh using 1
        rw [sub_smul, one_smul, smul_add]
        abel
      let F := (ball 0 r).indicator (fun x : E => ENNReal.ofReal (g x))
      have hF : Measurable F := hg.ennreal_ofReal.indicator isOpen_ball.measurableSet
      calc
        _ = ∫⁻ x in S, F (x + t • h) := by
          apply lintegral_congr_ae
          have hs : MeasurableSet S := isOpen_ball.measurableSet.inter
            (isOpen_ball.measurableSet.preimage (measurable_id.add_const h))
          filter_upwards [ae_restrict_mem hs] with x hx
          exact (indicator_of_mem (H x hx) (fun y : E => ENNReal.ofReal (g y))).symm
        _ ≤ ∫⁻ x, F (x + t • h) := lintegral_mono' (Measure.restrict_le_self (μ := (volume : Measure (E)))) le_rfl
        _ = ∫⁻ x, F x := by
          have hpres := measurePreserving_add_right (volume : Measure (E)) (t • h)
          exact hpres.lintegral_comp hF
        _ = _ := lintegral_indicator isOpen_ball.measurableSet _
    _ = _ := by simp [T]

private theorem ball_fractional_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {r a : ℝ} {f : E → F} {g : E → ℝ}
    (hfm : Measurable f) (hgm : Measurable g)
    (hf : ContDiffOn ℝ 1 f (ball 0 r)) (hg : ContinuousOn g (ball 0 r))
    (hg₀ : ∀ z ∈ ball 0 r, 0 ≤ g z)
    (hfg : ∀ z ∈ ball 0 r, ‖fderiv ℝ f z‖ ≤ g z) :
    (∫⁻ xy, ENNReal.ofReal (‖f xy.1 - f xy.2‖ / dist xy.1 xy.2 ^ a)
      ∂(volume.restrict (ball 0 r)).prod (volume.restrict (ball 0 r))) ≤
    (∫⁻ h : E in ball 0 (2 * r), ENNReal.ofReal (‖h‖ ^ (1 - a))) *
      ∫⁻ x in ball 0 r, ENNReal.ofReal (g x) := by
  let A := ball (0 : E) r
  let K := fun xy : E × E => ENNReal.ofReal
    (‖f xy.1 - f xy.2‖ / dist xy.1 xy.2 ^ a)
  have hK : Measurable K :=
    (((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)).norm.div
      ((continuous_fst.dist continuous_snd).measurable.pow_const a)).ennreal_ofReal
  let F₀ := fun x y => A.indicator (fun y => K (x, y)) y
  have hF₀ : Measurable (Function.uncurry F₀) := by
    change Measurable ((Prod.snd ⁻¹' A).indicator K)
    exact hK.indicator (isOpen_ball.measurableSet.preimage measurable_snd)
  let F₁ := fun h x => F₀ x (x + h)
  have hF₁ : Measurable (Function.uncurry F₁) :=
    hF₀.comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))
  have htrans (x : E) : (∫⁻ y, F₀ x y) = ∫⁻ h, F₁ h x := by
    change (∫⁻ y, F₀ x y) = ∫⁻ h, F₀ x (x + h)
    exact ((measurePreserving_add_left (volume : Measure E) x).lintegral_comp
      (hF₀.comp (measurable_const.prodMk measurable_id))).symm
  let W := fun h : E => ENNReal.ofReal (‖h‖ ^ (1 - a))
  have hW : Measurable W := by dsimp only [W]; fun_prop
  let M := ∫⁻ x in A, ENNReal.ofReal (g x)
  change (∫⁻ xy, K xy ∂(volume.restrict A).prod (volume.restrict A)) ≤ _
  rw [lintegral_prod _ hK.aemeasurable]
  have hinner (x : E) : (∫⁻ y in A, K (x, y)) = ∫⁻ h, F₁ h x :=
    (lintegral_indicator (isOpen_ball.measurableSet : MeasurableSet A)
      (fun y => K (x, y))).symm.trans (htrans x)
  simp_rw [hinner]
  have hs' : AEMeasurable (Function.uncurry (fun x h => F₁ h x))
      ((volume.restrict A).prod volume) := (hF₁.comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_swap hs']
  calc
    _ ≤ ∫⁻ h, (ball 0 (2 * r)).indicator (fun h => W h * M) h := by
      apply lintegral_mono
      intro h
      change (∫⁻ x in A, F₁ h x) ≤ _
      let S := {x | x ∈ A ∧ x + h ∈ A}
      have hs : MeasurableSet S := isOpen_ball.measurableSet.inter
        (isOpen_ball.measurableSet.preimage (measurable_id.add_const h))
      have hi : (∫⁻ x in A, F₁ h x) = ∫⁻ x in S, K (x, x + h) := by
        have he : F₁ h = ((fun x : E => x + h) ⁻¹' A).indicator
            (fun x => K (x, x + h)) := by
          funext x
          by_cases hx : x + h ∈ A <;> simp [F₁, F₀, hx]
        have hAh : MeasurableSet ((fun x : E => x + h) ⁻¹' A) :=
          isOpen_ball.measurableSet.preimage (measurable_id.add_const h)
        rw [he, lintegral_indicator hAh, Measure.restrict_restrict hAh, inter_comm]
        rfl
      rw [hi]
      by_cases hh : h ∈ ball 0 (2 * r)
      · rw [indicator_of_mem hh]
        calc
          _ ≤ ∫⁻ x in S, W h * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (x + t • h)) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem hs] with x hx
            by_cases h0 : h = 0
            · simp [K, h0]
            have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
            have hdist : dist x (x + h) = ‖h‖ := by
              simp [dist_eq_norm, show x - (x + h) = -h by abel]
            have he : ENNReal.ofReal (‖h‖ ^ a) ≠ 0 := by positivity
            have he' : ENNReal.ofReal (‖h‖ ^ a) ≠ ⊤ := ENNReal.ofReal_ne_top
            have H := segment_estimate hf hg hg₀ hfg hx.1 hx.2
            rw [norm_sub_rev] at H
            simp only [K, hdist, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _)]
            apply (ENNReal.div_le_iff he he').2
            have hw : W h * ENNReal.ofReal (‖h‖ ^ a) = ENNReal.ofReal ‖h‖ := by
              change ENNReal.ofReal (‖h‖ ^ (1 - a)) * _ = _
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
                ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            rw [mul_right_comm, hw]
            exact H
          _ ≤ W h * M := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl (setLIntegral_segment h hgm)
      · rw [indicator_of_notMem hh]
        have hS : S = ∅ := by
          apply eq_empty_iff_forall_notMem.2
          rintro x ⟨hx, hy⟩
          apply hh
          rw [mem_ball_zero_iff] at hx hy ⊢
          calc
            ‖h‖ = ‖(x + h) - x‖ := by rw [add_sub_cancel_left]
            _ ≤ ‖x + h‖ + ‖x‖ := norm_sub_le _ _
            _ < 2 * r := by linarith
        simp [hS]
    _ = _ := by
      rw [lintegral_indicator isOpen_ball.measurableSet, lintegral_mul_const _ hW]

end BallEstimate

private def graphMap {d : ℕ} (p ν : Point d) (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (h : Point (d - 1) → ℝ) (z : Point (d - 1)) : Point d := p + E z - h z • ν

private theorem graph_frame_norm {d : ℕ} {ν : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    (hn : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0})
    (z : Point (d - 1)) (t : ℝ) :
    ‖E z - t • ν‖ ^ 2 = ‖z‖ ^ 2 + ‖t‖ ^ 2 := by
  have hm : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
  change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hm
  have hz : inner ℝ (E z) ν = 0 := by rwa [hE] at hm
  rw [norm_sub_sq_real, real_inner_smul_right, hz, mul_zero, mul_zero, sub_zero,
    norm_smul, hn, mul_one, E.norm_map]

private theorem graph_dist_le {d : ℕ} {p ν : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ}
    (hn : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0})
    (z w : Point (d - 1)) :
    dist z w ≤ dist (graphMap p ν E h z) (graphMap p ν E h w) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hd : graphMap p ν E h z - graphMap p ν E h w = E (z - w) - (h z - h w) • ν := by
    simp only [graphMap, map_sub, sub_smul]
    abel
  rw [hd]
  have hs := graph_frame_norm hn hE (z - w) (h z - h w)
  nlinarith [norm_nonneg (z - w), norm_nonneg (E (z - w) - (h z - h w) • ν),
    sq_nonneg ‖h z - h w‖]

private theorem graph_cover {d : ℕ} {D : Set (Point d)} {p ν : Point d} {r : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen D) (hr : 0 < r) (H : BoundaryGraph D p ν r E h) :
    ball p r ∩ frontier D ⊆ graphMap p ν E h '' ball 0 r := by
  intro x hx
  let e := inwardChart p ν E H.1 H.2.1
  obtain ⟨⟨z, t⟩, he⟩ := e.surjective x
  have he' : x = p + E z - t • ν := he.symm.trans (inwardChart_apply _ _ _ _ _ _ _)
  have hdx : ‖E z - t • ν‖ = dist x p := by
    rw [dist_eq_norm, he', show p + E z - t • ν - p = E z - t • ν by abel]
  have hzn : ‖z‖ ≤ ‖E z - t • ν‖ := by
    nlinarith [graph_frame_norm H.1 H.2.1 z t, norm_nonneg z, norm_nonneg (E z - t • ν),
      sq_nonneg ‖t‖]
  have htn : ‖t‖ ≤ ‖E z - t • ν‖ := by
    nlinarith [graph_frame_norm H.1 H.2.1 z t, norm_nonneg t, norm_nonneg (E z - t • ν),
      sq_nonneg ‖z‖]
  have hz : z ∈ ball 0 r := mem_ball_zero_iff.2 (hzn.trans_lt (hdx ▸ hx.1))
  have ht : t ∈ Ioo (-r) r :=
    abs_lt.mp ((Real.norm_eq_abs t ▸ htn).trans_lt (hdx ▸ hx.1))
  have htx := (graph_frontier hD hr H hz ht).1 (he' ▸ hx.2)
  exact ⟨z, hz, by simpa [graphMap, htx] using he'.symm⟩

private theorem graph_on_boundary {d : ℕ} {D : Set (Point d)} {p ν : Point d} {r : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen D) (hr : 0 < r) (H : BoundaryGraph D p ν r E h) :
    MapsTo (graphMap p ν E h) (ball 0 r) (frontier D) := by
  intro z hz
  have habs := abs_lt.mp (H.2.2.2.2.2.1 z hz)
  exact (graph_frontier hD hr H hz (t := h z) ⟨by linarith, by linarith⟩).2 rfl

private theorem tangent_deriv_bound {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    (v : Point d → Vec ι) (x w : Point d) (hw : inner ℝ (Ω.normal x) w = 0) :
    ‖fderiv ℝ v x w‖ ≤ (Fintype.card ι * d : ℝ) * ‖dataClassicalTangent Ω v x‖ * ‖w‖ := by
  classical
  let L := fderiv ℝ v x
  let n := Ω.normal x
  let P : Point d →L[ℝ] Point d := ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n
  have hP (z : Point d) : P z = project n z := rfl
  have hb : (∑ i, w i • basis i) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  have hw' : (∑ i, w i • project n (basis i)) = w := by
    simp only [← hP, ← map_smul, ← map_sum, hb]
    simp [hP, project, n, hw]
  have hcol (i : Fin d) : ‖L (project n (basis i))‖ ≤
      (Fintype.card ι : ℝ) * ‖dataClassicalTangent Ω v x‖ := by
    let z := L (project n (basis i))
    have hz : ∑ a, z a • EuclideanSpace.single a (1 : ℝ) = z := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun ι ℝ).sum_repr z
    calc
      ‖z‖ ≤ ∑ a, ‖z a • EuclideanSpace.single a (1 : ℝ)‖ := by
        conv_lhs => rw [← hz]
        exact norm_sum_le _ _
      _ ≤ ∑ _ : ι, ‖dataClassicalTangent Ω v x‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
        exact PiLp.norm_apply_le (dataClassicalTangent Ω v x) (a, i)
      _ = _ := by simp
  calc
    ‖L w‖ ≤ ∑ i, |w i| * ‖L (project n (basis i))‖ := by
      conv_lhs => rw [← hw', map_sum]
      simpa only [map_smul, norm_smul, Real.norm_eq_abs] using
        norm_sum_le (s := Finset.univ) (fun i => w i • L (project n (basis i)))
    _ ≤ ∑ _ : Fin d, ‖w‖ * ((Fintype.card ι : ℝ) * ‖dataClassicalTangent Ω v x‖) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul (PiLp.norm_apply_le w i) (hcol i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem chart_derivative {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    {p : Point d} {r M : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen Ω.interior) (hr : 0 < r)
    (H : BoundaryGraph Ω.interior p (Ω.normal p) r E h)
    (hs : ∀ q ∈ boundary Ω, ‖Ω.normal q‖ = 1 ∧
      Ω.interior ⊆ halfSpace (Ω.normal q) (inner ℝ q (Ω.normal q)))
    (hM : 0 ≤ M) (hMh : ∀ z ∈ ball 0 r, ‖fderiv ℝ h z‖ ≤ M)
    {v : Point d → Vec ι} (hv : SmoothNear (boundary Ω) v) :
    let γ := graphMap p (Ω.normal p) E h
    ContDiffOn ℝ 1 (v ∘ γ) (ball 0 r) ∧ ∀ z ∈ ball 0 r,
      ‖fderiv ℝ (v ∘ γ) z‖ ≤
        ((Fintype.card ι * d : ℝ) * (1 + M)) * ‖dataClassicalTangent Ω v (γ z)‖ := by
  intro γ
  obtain ⟨U, hU, hsub, hvU⟩ := hv
  have hγU : MapsTo γ (ball 0 r) U := (graph_on_boundary hD hr H).mono subset_rfl hsub
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_const.add E.toContinuousLinearMap.contDiff).sub (H.2.2.1.smul contDiff_const)
  refine ⟨(hvU.comp hγ.contDiffOn hγU).of_le (by simp), ?_⟩
  intro z hz
  let T := E.toContinuousLinearMap - (fderiv ℝ h z).smulRight (Ω.normal p)
  have ht : HasFDerivAt γ T z :=
    (E.toContinuousLinearMap.hasFDerivAt.const_add p).sub
      (((H.2.2.1.differentiable (by simp) z).hasFDerivAt).smul_const (Ω.normal p))
  have hv' := (hvU.contDiffAt (hU.mem_nhds (hγU hz))).differentiableAt (by simp)
  rw [(hv'.hasFDerivAt.comp z ht).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hTw : T w = E w - fderiv ℝ h z w • Ω.normal p := rfl
  have htan : inner ℝ (Ω.normal (γ z)) (T w) = 0 := by
    have hnorm := graph_normal hD hr H hs hz w (fderiv ℝ h z w)
    change _ * inner ℝ (T w) (Ω.normal (γ z)) = _ at hnorm
    rw [sub_self] at hnorm
    have hpos : 0 < Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2) := by positivity
    rw [real_inner_comm (T w) (Ω.normal (γ z))]
    exact (mul_eq_zero.mp hnorm).resolve_left hpos.ne'
  have hT : ‖T w‖ ≤ (1 + M) * ‖w‖ := by
    rw [hTw]
    calc
      _ ≤ ‖E w‖ + ‖fderiv ℝ h z w • Ω.normal p‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + M * ‖w‖ := by
        rw [E.norm_map, norm_smul, H.1, mul_one]
        exact add_le_add (le_refl _) (((fderiv ℝ h z).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hMh z hz) (norm_nonneg _)))
      _ = _ := by ring
  change ‖fderiv ℝ v (γ z) (T w)‖ ≤ _
  calc
    _ ≤ (Fintype.card ι * d : ℝ) * ‖dataClassicalTangent Ω v (γ z)‖ * ‖T w‖ :=
      tangent_deriv_bound Ω v _ _ htan
    _ ≤ (Fintype.card ι * d : ℝ) * ‖dataClassicalTangent Ω v (γ z)‖ * ((1 + M) * ‖w‖) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring

private theorem tangent_continuousOn {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    {v : Point d → Vec ι} (hv : SmoothNear (boundary Ω) v) :
    ContinuousOn (dataClassicalTangent Ω v) (boundary Ω) := by
  obtain ⟨U, hU, hUv, hv'⟩ := hv
  obtain ⟨W, _, hW, hn⟩ := Ω.smoothNormal
  have hn' := hn.continuousOn.mono hW
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  rintro ⟨i, j⟩
  have hP : ContinuousOn (fun x => project (Ω.normal x) (basis j)) (boundary Ω) :=
    continuousOn_const.sub ((hn'.inner (𝕜 := ℝ) continuousOn_const).smul hn')
  exact (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp_continuousOn
    (((hv'.continuousOn_fderiv_of_isOpen hU (by simp)).mono hUv).clm_apply hP)

private theorem chart_fractional_bound {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Domain d)
    [IsFiniteMeasure (surface Ω)]
    {p : Point d} {r M s : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hd : 2 ≤ d) (hD : IsOpen Ω.interior) (hr : 0 < r)
    (H : BoundaryGraph Ω.interior p (Ω.normal p) r E h)
    (hs : ∀ q ∈ boundary Ω, ‖Ω.normal q‖ = 1 ∧
      Ω.interior ⊆ halfSpace (Ω.normal q) (inner ℝ q (Ω.normal q)))
    (hM : 0 ≤ M) (hMh : ∀ z ∈ ball 0 r, ‖fderiv ℝ h z‖ ≤ M) (hs₀ : 0 < s)
    {v v' : Point d → Vec ι} (hv : SmoothNear (boundary Ω) v)
    (hvm : Measurable v') (hve : EqOn v' v (boundary Ω)) :
    let γ := graphMap p (Ω.normal p) E h
    let σ := (surface Ω).restrict (γ '' ball 0 r)
    let K := ∫⁻ z : Point (d - 1) in ball 0 (2 * r),
      ENNReal.ofReal (‖z‖ ^ (1 - (((d - 1 : ℕ) : ℝ) + s)))
    (∫⁻ xy, ENNReal.ofReal (boundaryFractionalIntegrand s v' xy) ∂σ.prod σ) ≤
      ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) ^ 2 * K *
        ENNReal.ofReal ((Fintype.card ι * d : ℝ) * (1 + M)) *
        ∫⁻ x, ENNReal.ofReal ‖dataClassicalTangent Ω v x‖ ∂surface Ω := by
  classical
  intro γ σ K
  let A := ball (0 : Point (d - 1)) r
  let μ : Measure (Point (d - 1)) := volume.restrict A
  let J := fun z : Point (d - 1) => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
  let Jmax := ENNReal.ofReal (Real.sqrt (1 + M ^ 2))
  let F := fun xy => ENNReal.ofReal (boundaryFractionalIntegrand s v' xy)
  have hF : Measurable F := by
    exact (((hvm.comp measurable_fst).sub (hvm.comp measurable_snd)).norm.div
      ((continuous_fst.dist continuous_snd).measurable.pow_const _)).ennreal_ofReal
  have hγ : Continuous γ :=
    (continuous_const.add E.continuous).sub (H.2.2.1.continuous.smul continuous_const)
  have hgb : MapsTo γ A (boundary Ω) := graph_on_boundary hD hr H
  have harea : Measure.map γ (μ.withDensity J) = σ :=
    GraphSurfaceArea.proof Ω.interior p (Ω.normal p) r E h hd hr H
  have hJ : (fun _ : Point (d - 1) => (1 : ℝ≥0∞)) ≤ᵐ[μ] J := ae_of_all _ fun z => by
    change 1 ≤ ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖fderiv ℝ h z‖]))
  have hJ' : J ≤ᵐ[μ] fun _ => Jmax := by
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet A)] with z hz
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by
      nlinarith [hMh z hz, norm_nonneg (fderiv ℝ h z)]))
  have hμJ : μ ≤ μ.withDensity J :=
    (withDensity_one (μ := μ)).symm.le.trans
      (withDensity_mono (f := (1 : Point (d - 1) → ℝ≥0∞)) hJ)
  have hJμ : μ.withDensity J ≤ Jmax • μ := by
    simpa only [withDensity_const] using withDensity_mono hJ'
  have hσle : σ ≤ Measure.map γ (Jmax • μ) := by
    rw [← harea]
    exact Measure.map_mono hJμ hγ.measurable
  have hσge : Measure.map γ μ ≤ σ := by
    rw [← harea]
    exact Measure.map_mono hμJ hγ.measurable
  let c := (Fintype.card ι * d : ℝ) * (1 + M)
  let f := v' ∘ γ
  let g₀ := fun z => c * ‖dataClassicalTangent Ω v (γ z)‖
  let g := A.indicator g₀
  have hgc : ContinuousOn g₀ A :=
    continuousOn_const.mul (((tangent_continuousOn Ω hv).comp hγ.continuousOn hgb).norm)
  have hge : EqOn g g₀ A := fun z hz => indicator_of_mem hz _
  have hgm : Measurable g := by
    rw [show g = A.piecewise g₀ 0 from rfl]
    exact hgc.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
  have hfg := chart_derivative Ω hD hr H hs hM hMh hv
  have hfe : EqOn f (v ∘ γ) A := fun z hz => hve (hgb hz)
  have hfd := hfg.1.congr hfe
  have hgd : ∀ z ∈ A, ‖fderiv ℝ f z‖ ≤ g z := by
    intro z hz
    have hz' : ∀ᶠ z' in 𝓝 z, z' ∈ A := isOpen_ball.mem_nhds hz
    have he : f =ᶠ[𝓝 z] v ∘ γ := hz'.mono hfe
    rw [he.fderiv_eq, hge hz]
    exact hfg.2 z hz
  have hgc' := hgc.congr hge
  have hgn : ∀ z ∈ A, 0 ≤ g z := fun z hz => by rw [hge hz]; dsimp [g₀, c]; positivity
  have he : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (show 1 ≤ d by omega)
  let P := fun xy : Point (d - 1) × Point (d - 1) => ENNReal.ofReal
    (‖f xy.1 - f xy.2‖ / dist xy.1 xy.2 ^ (((d - 1 : ℕ) : ℝ) + s))
  have hP (xy : Point (d - 1) × Point (d - 1)) :
      F (Prod.map γ γ xy) ≤ P xy := by
    rcases xy with ⟨z, w⟩
    by_cases hzw : z = w
    · subst w
      simp [F, P, f, boundaryFractionalIntegrand]
    have hpos : 0 < dist z w := dist_pos.mpr hzw
    have hpow : 0 ≤ ((d - 1 : ℕ) : ℝ) + s := by positivity
    apply ENNReal.ofReal_le_ofReal
    change ‖f z - f w‖ / dist (γ z) (γ w) ^ ((d : ℝ) - 1 + s) ≤ _
    rw [← he]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hpos _)
    exact Real.rpow_le_rpow hpos.le (graph_dist_le H.1 H.2.1 z w) hpow
  have hgint : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal c *
      ∫⁻ x, ENNReal.ofReal ‖dataClassicalTangent Ω v x‖ ∂surface Ω := by
    let Q := fun x => ENNReal.ofReal ‖dataClassicalTangent Ω v x‖
    have hQ : AEMeasurable Q (surface Ω) :=
      ((tangent_continuousOn Ω hv).norm.aemeasurable isClosed_frontier.measurableSet).ennreal_ofReal
    have hmap : Measure.map γ μ ≤ surface Ω := hσge.trans Measure.restrict_le_self
    have hQ' := hQ.mono_measure hmap
    calc
      _ = ∫⁻ z, ENNReal.ofReal c * Q (γ z) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet A)] with z hz
        rw [hge hz]
        exact ENNReal.ofReal_mul (by dsimp [c]; positivity)
      _ = ENNReal.ofReal c * ∫⁻ x, Q x ∂Measure.map γ μ := by
        change (∫⁻ z, ENNReal.ofReal c * (Q ∘ γ) z ∂μ) = _
        rw [lintegral_const_mul'' _ (hQ'.comp_measurable hγ.measurable),
          lintegral_map' hQ' hγ.measurable.aemeasurable]
        rfl
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono' hmap le_rfl)
  have hJtop : Jmax ≠ ⊤ := ENNReal.ofReal_ne_top
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let : IsFiniteMeasure σ := by
    change IsFiniteMeasure ((surface Ω).restrict (γ '' ball 0 r))
    infer_instance
  let : IsFiniteMeasure (Jmax • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hJtop.lt_top (measure_lt_top μ _)
  calc
    _ ≤ ∫⁻ xy, F xy ∂(Measure.map γ (Jmax • μ)).prod (Measure.map γ (Jmax • μ)) :=
      lintegral_mono' (Measure.prod_mono hσle hσle) le_rfl
    _ = Jmax ^ 2 * ∫⁻ xy, F (Prod.map γ γ xy) ∂μ.prod μ := by
      rw [Measure.map_prod_map _ _ hγ.measurable hγ.measurable,
        lintegral_map hF (hγ.measurable.prodMap hγ.measurable),
        Measure.prod_smul_left, Measure.prod_smul_right, ← smul_assoc,
        smul_eq_mul, ← pow_two, lintegral_smul_measure]
      rfl
    _ ≤ Jmax ^ 2 * ∫⁻ xy, P xy ∂μ.prod μ :=
      mul_le_mul' le_rfl (lintegral_mono hP)
    _ ≤ Jmax ^ 2 * (K * ∫⁻ z, ENNReal.ofReal (g z) ∂μ) :=
      mul_le_mul' le_rfl (ball_fractional_bound (hvm.comp hγ.measurable) hgm hfd hgc' hgn hgd)
    _ ≤ _ := by
      change _ ≤ Jmax ^ 2 * K * ENNReal.ofReal c *
        ∫⁻ x, ENNReal.ofReal ‖dataClassicalTangent Ω v x‖ ∂surface Ω
      simpa only [mul_assoc] using mul_le_mul' (a := Jmax ^ 2) le_rfl (mul_le_mul' (a := K) le_rfl hgint)

private theorem measurable_kernel {d : ℕ} {ι : Type*} [Fintype ι] {s : ℝ}
    {v : Point d → Vec ι} (hv : Measurable v) :
    Measurable (boundaryFractionalIntegrand s v) :=
  ((hv.comp measurable_fst).sub (hv.comp measurable_snd)).norm.div
    ((continuous_fst.dist continuous_snd).measurable.pow_const _)

private theorem aemeasurable_kernel {d : ℕ} {ι : Type*} [Fintype ι] {s : ℝ}
    {μ : Measure (Point d)} [SFinite μ] {v : Point d → Vec ι} (hv : AEMeasurable v μ) :
    AEMeasurable (boundaryFractionalIntegrand s v) (μ.prod μ) :=
  ((hv.comp_fst).sub (hv.comp_snd)).norm.div
    ((continuous_fst.dist continuous_snd).measurable.pow_const _).aemeasurable

private theorem kernel_nonneg {d : ℕ} {ι : Type*} [Fintype ι] {s : ℝ}
    {v : Point d → Vec ι} (xy : Point d × Point d) : 0 ≤ boundaryFractionalIntegrand s v xy :=
  div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)

private theorem smooth_fractional_bound {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    [IsFiniteMeasure (surface Ω)] {ι : Type*} [Fintype ι] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ A C : ℝ≥0∞, A ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ (v : Point d → Vec ι),
      SmoothNear (boundary Ω) v →
      (∫⁻ xy, ENNReal.ofReal (boundaryFractionalIntegrand s v xy)
        ∂(surface Ω).prod (surface Ω)) ≤
      A * (∫⁻ x, ENNReal.ofReal ‖v x‖ ∂surface Ω) +
      C * (∫⁻ x, ENNReal.ofReal ‖dataClassicalTangent Ω v x‖ ∂surface Ω) := by
  classical
  let μ := surface Ω
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨hD, _, _, _, hs, _⟩ := DomainClassBasic.proof Ω Ω.interior Ω.normal hd hclass
  obtain ⟨r, M, hr, _, hM, hcharts⟩ := DomainClassCharts.proof Ω hd
  let δ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover (fun p : boundary Ω => ball p.val δ)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self hδ⟩)
  choose E h hh hb using fun p : boundary Ω => hcharts Ω.interior Ω.normal hclass p p.property
  have hb' (p : boundary Ω) (z : Point (d - 1)) (hz : z ∈ ball 0 r) :
      ‖fderiv ℝ (h p) z‖ ≤ M 1 := by
    simpa only [norm_iteratedFDeriv_one] using hb p 1 z hz
  let J := ENNReal.ofReal (Real.sqrt (1 + (M 1) ^ 2))
  let K := ∫⁻ z : Point (d - 1) in ball 0 (2 * r),
    ENNReal.ofReal (‖z‖ ^ (1 - (((d - 1 : ℕ) : ℝ) + s)))
  let L := ENNReal.ofReal ((Fintype.card ι * d : ℝ) * (1 + M 1))
  let C := J ^ 2 * K * L
  have hC : C ≠ ⊤ := by
    have hK : K ≠ ⊤ := (radial_integral_finite (k := d - 1) (by omega) hs₁).ne
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hK) ENNReal.ofReal_ne_top
  let b := (d : ℝ) - 1 + s
  let A := ENNReal.ofReal ((δ ^ b)⁻¹)
  refine ⟨A * (2 * μ univ), (S.card : ℝ≥0∞) * C,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)),
    ENNReal.mul_ne_top (by simp) hC, ?_⟩
  intro v hv
  have hv₀ := hv
  obtain ⟨U, _, hU, hvU⟩ := hv
  let v' := (boundary Ω).indicator v
  have hv' : Measurable v' :=
    (hvU.continuousOn.mono hU).measurable_piecewise continuousOn_const
      isClosed_frontier.measurableSet
  have he : EqOn v' v (boundary Ω) := fun x hx => indicator_of_mem hx _
  have hae : ∀ᵐ x ∂μ, x ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  have hpair : ∀ᵐ xy ∂μ.prod μ, xy.1 ∈ boundary Ω ∧ xy.2 ∈ boundary Ω :=
    (Measure.quasiMeasurePreserving_fst.ae hae).and (Measure.quasiMeasurePreserving_snd.ae hae)
  let F := fun xy => ENNReal.ofReal (boundaryFractionalIntegrand s v' xy)
  let V := fun x => ENNReal.ofReal ‖v' x‖
  let Far := fun xy : Point d × Point d => A * (V xy.1 + V xy.2)
  let T (p : boundary Ω) := ball p.val r ×ˢ ball p.val r
  let Near (p : boundary Ω) := (T p).indicator F
  let N := ∫⁻ x, V x ∂μ
  let D := ∫⁻ x, ENNReal.ofReal ‖dataClassicalTangent Ω v x‖ ∂μ
  have hF : Measurable F := (measurable_kernel hv').ennreal_ofReal
  have hV : Measurable V := hv'.norm.ennreal_ofReal
  have hNear p : Measurable (Near p) :=
    hF.indicator (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)
  have hbound : F ≤ᵐ[μ.prod μ] fun xy => Far xy + ∑ p ∈ S, Near p xy := by
    filter_upwards [hpair] with xy hxy
    by_cases hdist : dist xy.1 xy.2 < δ
    · obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.1 (hS hxy.1)
      have hpy : dist xy.2 p < r := by
        have ht := dist_triangle xy.2 xy.1 p
        rw [dist_comm xy.2 xy.1] at ht
        change dist xy.1 p < δ at hpx
        dsimp [δ] at hdist hpx
        linarith
      have hpx' : dist xy.1 p < r := hpx.trans (by dsimp [δ]; linarith)
      have hmem : xy ∈ T p := ⟨hpx', hpy⟩
      exact le_trans (by
        rw [← indicator_of_mem hmem F]
        exact Finset.single_le_sum (f := fun p => Near p xy) (fun _ _ => zero_le) hp)
        (le_add_of_nonneg_left zero_le)
    · apply le_trans _ (le_add_of_nonneg_right zero_le)
      change ENNReal.ofReal (‖v' xy.1 - v' xy.2‖ / dist xy.1 xy.2 ^ b) ≤
        ENNReal.ofReal ((δ ^ b)⁻¹) * (ENNReal.ofReal ‖v' xy.1‖ + ENNReal.ofReal ‖v' xy.2‖)
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hδ.le _))]
      apply ENNReal.ofReal_le_ofReal
      have hb₀ : 0 ≤ b := by
        dsimp [b]
        have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hδ _)
        (Real.rpow_le_rpow hδ.le (le_of_not_gt hdist) hb₀)).trans
        (div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.rpow_nonneg hδ.le _))
  have hfar : (∫⁻ xy, Far xy ∂μ.prod μ) = A * (2 * μ univ) * N := by
    let V₁ : Point d × Point d → ℝ≥0∞ := V ∘ Prod.fst
    let V₂ : Point d × Point d → ℝ≥0∞ := V ∘ Prod.snd
    have hm₁ : Measurable V₁ := hV.comp measurable_fst
    have hm₂ : Measurable V₂ := hV.comp measurable_snd
    have hi₁ : (∫⁻ xy, V₁ xy ∂μ.prod μ) = N * μ univ := by
      rw [lintegral_prod _ hm₁.aemeasurable]
      change (∫⁻ x, ∫⁻ _ : Point d, V x ∂μ ∂μ) = _
      simp_rw [lintegral_const]
      exact lintegral_mul_const _ hV
    have hi₂ : (∫⁻ xy, V₂ xy ∂μ.prod μ) = N * μ univ := by
      rw [lintegral_prod _ hm₂.aemeasurable]
      change (∫⁻ _ : Point d, N ∂μ) = _
      exact lintegral_const _
    change (∫⁻ xy, A * (V₁ + V₂) xy ∂μ.prod μ) = _
    rw [lintegral_const_mul _ (hm₁.add hm₂)]
    change A * (∫⁻ xy, V₁ xy + V₂ xy ∂μ.prod μ) = _
    rw [lintegral_add_left hm₁, hi₁, hi₂]
    simp only [two_mul, add_mul, mul_add]
    ac_rfl
  have hnear (p : boundary Ω) : (∫⁻ xy, Near p xy ∂μ.prod μ) ≤ C * D := by
    let σ := μ.restrict (graphMap p.val (Ω.normal p) (E p) (h p) '' ball 0 r)
    have hm : μ.restrict (ball p.val r) ≤ σ := Measure.restrict_mono_ae <|
      hae.mono fun x hx hxp => graph_cover hD hr (hh p) ⟨hxp, hx⟩
    change (∫⁻ xy, (T p).indicator F xy ∂μ.prod μ) ≤ _
    rw [lintegral_indicator (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet),
      ← Measure.prod_restrict]
    exact (lintegral_mono' (Measure.prod_mono hm hm) le_rfl).trans
      (chart_fractional_bound Ω hd hD hr (hh p) hs (hM 1) (hb' p) hs₀ hv₀ hv' he)
  have hpeq : (fun xy => ENNReal.ofReal (boundaryFractionalIntegrand s v xy)) =ᵐ[μ.prod μ] F := by
    filter_upwards [hpair] with xy hxy
    simp [F, boundaryFractionalIntegrand, he hxy.1, he hxy.2]
  have hnEq : N = ∫⁻ x, ENNReal.ofReal ‖v x‖ ∂μ :=
    lintegral_congr_ae (hae.mono fun x hx => by rw [show V x = ENNReal.ofReal ‖v' x‖ from rfl, he hx])
  rw [lintegral_congr_ae hpeq, ← hnEq]
  calc
    _ ≤ ∫⁻ xy, Far xy + ∑ p ∈ S, Near p xy ∂μ.prod μ := lintegral_mono_ae hbound
    _ ≤ _ := by
      have hFar : Measurable Far :=
        ((hV.comp measurable_fst).add (hV.comp measurable_snd)).const_mul A
      rw [lintegral_add_left hFar, lintegral_finsetSum _ (fun p _ => hNear p), hfar]
      apply add_le_add (le_refl _)
      calc
        _ ≤ ∑ _ ∈ S, C * D := Finset.sum_le_sum fun p _ => hnear p
        _ = _ := by
          simp [nsmul_eq_mul, mul_assoc, D]
          rfl

private theorem finite_boundary_measure {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    IsFiniteMeasure (surface Ω) := by
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨R, hR, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hupper⟩ := DomainSurfaceBall.proof Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] ball 0 R :=
    (ae_restrict_mem isClosed_frontier.measurableSet :
      ∀ᵐ x ∂surface Ω, x ∈ boundary Ω).mono fun _ hx _ => hsub hx
  exact ⟨(measure_mono_ae hcover).trans_lt
    ((hupper Ω.interior Ω.normal hclass 0 R hR).trans_lt ENNReal.ofReal_lt_top)⟩

private theorem lIntegral_norm_le {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {v : X → F} {B : ℝ} (hv : LpBound 2 μ v B) :
    (∫⁻ x, ENNReal.ofReal ‖v x‖ ∂μ) ≤ (μ univ ^ (1 / 2 : ℝ)) * ENNReal.ofReal B := by
  have h2 : exponent 2 = 2 := by norm_num [exponent]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ exponent 2 by rw [h2]; norm_num) hv.1.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hv.1.aestronglyMeasurable] at hle
  have hb : eLpNorm v (exponent 2) μ ≤ ENNReal.ofReal B := by
    rw [← ofReal_lpNorm hv.1]
    exact ENNReal.ofReal_le_ofReal hv.2
  have he : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (exponent 2).toReal = 1 / 2 := by
    rw [h2]
    norm_num
  rw [he] at hle
  simp_rw [ofReal_norm]
  exact hle.trans ((mul_le_mul' hb (le_refl _)).trans_eq (mul_comm _ _))

private theorem fatou_uniform {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ≥0∞} {g : X → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (f n) μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hB : ∀ n, (∫⁻ x, f n x ∂μ) ≤ B) : (∫⁻ x, g x ∂μ) ≤ B := by
  calc
    _ = ∫⁻ x, liminf (fun n => f n x) atTop ∂μ := lintegral_congr_ae (h.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le' hm
    _ ≤ B := liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hB n))

/-- The chart estimate and Fatou's lemma give the fractional bound with one
first-order approximating sequence. -/
public theorem DataFractionalFromSmooth.proof : DataFractionalFromSmooth.Stmt := by
  intro d Ω hd ι _ s hs₀ hs₁
  let μ := surface Ω
  let : IsFiniteMeasure μ := finite_boundary_measure Ω hd
  obtain ⟨A, C, hA, hC, hs⟩ := smooth_fractional_bound (ι := ι) Ω hd hs₀ hs₁
  let M := μ univ ^ (1 / 2 : ℝ)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  let N := A * M + C * M
  have hN : N ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hA hM, ENNReal.mul_ne_top hC hM⟩
  refine ⟨1 + M.toReal + N.toReal, by positivity, ?_⟩
  intro u v B hB hv hb hdif hlim
  have hv₂ (j : ℕ) : MemLp (v j) 2 μ := by
    simpa only [show exponent 2 = 2 by norm_num [exponent]] using (hb j).1.1
  have hu₂ : MemLp u 2 μ := by
    convert (hv₂ 0).sub (hdif 0) using 1
    ext x
    exact (sub_sub_cancel _ _).symm
  have hconv : TendstoInMeasure μ v atTop u := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    apply (ENNReal.tendsto_toReal_iff (fun j => (hdif j).eLpNorm_ne_top) ENNReal.zero_ne_top).1
    simpa only [normLp, ← toReal_eLpNorm, ENNReal.toReal_zero,
      show exponent 2 = 2 by norm_num [exponent]] using hlim
  obtain ⟨k, _, hk⟩ := hconv.exists_seq_tendsto_ae
  have hvC j : (∫⁻ x, ENNReal.ofReal ‖v j x‖ ∂μ) ≤ M * ENNReal.ofReal B :=
    lIntegral_norm_le (hb j).1
  have hDC j : (∫⁻ x, ENNReal.ofReal ‖dataClassicalTangent Ω (v j) x‖ ∂μ) ≤
      M * ENNReal.ofReal B := lIntegral_norm_le (hb j).2
  have hkerC j : (∫⁻ xy, ENNReal.ofReal (boundaryFractionalIntegrand s (v j) xy)
      ∂μ.prod μ) ≤ N * ENNReal.ofReal B := by
    refine (hs (v j) (hv j)).trans ?_
    change _ ≤ (A * M + C * M) * ENNReal.ofReal B
    rw [add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul' le_rfl (hvC j)) (mul_le_mul' le_rfl (hDC j))
  have hmval (j : ℕ) : AEMeasurable (fun x => ENNReal.ofReal ‖v j x‖) μ :=
    (hv₂ j).aestronglyMeasurable.aemeasurable.norm.ennreal_ofReal
  have hmker (j : ℕ) :
      AEMeasurable (fun xy => ENNReal.ofReal (boundaryFractionalIntegrand s (v j) xy)) (μ.prod μ) :=
    (aemeasurable_kernel (hv₂ j).aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hul : (∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ) ≤ M * ENNReal.ofReal B :=
    fatou_uniform (fun j => hmval (k j)) (hk.mono fun _ hx => ENNReal.tendsto_ofReal hx.norm)
      (fun j => hvC (k j))
  have hkp : ∀ᵐ xy ∂μ.prod μ, Tendsto
      (fun n => ENNReal.ofReal (boundaryFractionalIntegrand s (v (k n)) xy)) atTop
      (𝓝 (ENNReal.ofReal (boundaryFractionalIntegrand s u xy))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hk,
      Measure.quasiMeasurePreserving_snd.ae hk] with xy hx hy
    exact ENNReal.tendsto_ofReal ((hx.sub hy).norm.div_const _)
  have hul' := fatou_uniform (fun j => hmker (k j)) hkp (fun j => hkerC (k j))
  have hu : Integrable u μ := hu₂.integrable (by norm_num)
  have hnn : 0 ≤ᵐ[μ.prod μ] boundaryFractionalIntegrand s u :=
    ae_of_all _ kernel_nonneg
  have huf : Integrable (boundaryFractionalIntegrand s u) (μ.prod μ) :=
    ⟨(aemeasurable_kernel hu₂.aestronglyMeasurable.aemeasurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2
        (hul'.trans_lt (ENNReal.mul_lt_top hN.lt_top ENNReal.ofReal_lt_top))⟩
  refine ⟨⟨hu, huf⟩, ?_⟩
  have hbv : (∫ x, ‖u x‖ ∂μ) ≤ M.toReal * B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu.norm (ae_of_all _ fun _ => norm_nonneg _)] at hul
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) hul
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using h
  have hbf : (∫ xy, boundaryFractionalIntegrand s u xy ∂μ.prod μ) ≤ N.toReal * B := by
    rw [← ofReal_integral_eq_lintegral_ofReal huf hnn] at hul'
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top) hul'
    simpa only [ENNReal.toReal_ofReal (integral_nonneg kernel_nonneg),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using h
  exact (add_le_add hbv hbf).trans (by nlinarith)

end BoundaryLayers
