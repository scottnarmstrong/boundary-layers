/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Semicontinuity.Basic
public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Thickening

/-! Normal-ray averaging for the strip and trace estimates in SLN L2214–2268,
and the smooth-input extension used in SLN L2813–2816. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem ray_average {U : Set (Point d)} {v : Point d → F}
    (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) {y n : Point d} (hn : ‖n‖ = 1)
    {h : ℝ} (hh : 0 < h) (hpath : MapsTo (fun t : ℝ => y - t • n) (Icc 0 h) U)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖v (y - t • n)‖ ^ 2 ≤
      ∫ s in Ioo 0 h, (h⁻¹ + 1) * ‖v (y - s • n)‖ ^ 2 +
        ‖fderiv ℝ v (y - s • n)‖ ^ 2 := by
  let x := fun s : ℝ => y - s • n
  let g := fun s => ‖v (x s)‖ ^ 2
  let p := fun s => ‖fderiv ℝ v (x s)‖ ^ 2
  let b := fun s => g s + p s
  have hx : Continuous x := continuous_const.sub (continuous_id.smul continuous_const)
  have hg : ContinuousOn g (Icc 0 h) := (hv.continuousOn.comp hx.continuousOn hpath).norm.pow 2
  have hp : ContinuousOn p (Icc 0 h) :=
    ((hv.continuousOn_fderiv_of_isOpen hU (by simp)).comp hx.continuousOn hpath).norm.pow 2
  have hb : ContinuousOn b (Icc 0 h) := hg.add hp
  have hderiv (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivAt g (2 * inner ℝ (v (x s)) (fderiv ℝ v (x s) (-n))) s := by
    have hxs : HasDerivAt x (-n) s := by
      simpa [x, Pi.sub_def] using (hasDerivAt_const s y).sub ((hasDerivAt_id s).smul_const n)
    have hvx := ((hv.contDiffAt (hU.mem_nhds (hpath hs))).differentiableAt (by simp)).hasFDerivAt
    exact (hvx.comp_hasDerivAt s hxs).norm_sq
  have hspeed (s : ℝ) (hs : s ∈ Icc 0 h) : ‖deriv g s‖ ≤ b s := by
    rw [(hderiv s hs).deriv, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hn' : ‖fderiv ℝ v (x s) (-n)‖ ≤ ‖fderiv ℝ v (x s)‖ := by
      simpa [hn] using (fderiv ℝ v (x s)).le_opNorm (-n)
    have hi : ‖inner ℝ (v (x s)) (fderiv ℝ v (x s) (-n))‖ ≤
        ‖v (x s)‖ * ‖fderiv ℝ v (x s)‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn' (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hi (by norm_num)).trans (by
      dsimp [b, p, g]; nlinarith [sq_nonneg (‖v (x s)‖ - ‖fderiv ℝ v (x s)‖)])
  have hosc {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ h) :
      ‖g w - g u‖ ≤ ∫ s in Ioo 0 h, b s := by
    have hsub : Icc u w ⊆ Icc 0 h := Icc_subset_Icc hu hw
    have hbi := hb.intervalIntegrable_of_Icc (μ := volume) hh.le
    have he := norm_sub_le_integral_of_norm_deriv_le_of_le huw
      (hg.mono hsub)
      (fun s hs => (hderiv s (hsub (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt)
      (ae_of_all _ fun s hs => hspeed s (hsub (Ioo_subset_Icc_self hs)))
      ((hb.mono hsub).intervalIntegrable_of_Icc huw)
    have hi := intervalIntegral.integral_mono_interval hu huw hw
      (ae_of_all _ fun s => by dsimp [b, g, p]; positivity) hbi
    rw [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo] at hi
    exact he.trans hi
  let B := ∫ s in Ioo 0 h, b s
  have hgB : ∀ s ∈ Ioo 0 h, g t ≤ g s + B := by
    intro s hs
    have hdiff : g t - g s ≤ B := by
      apply (le_abs_self _).trans
      rcases le_total s t with hst | hts
      · exact hosc hs.1.le hst ht.2
      · rw [abs_sub_comm]
        exact hosc ht.1 hts hs.2.le
    linarith
  have hiG := hg.integrableOn_compact (μ := volume) isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hiP := hp.integrableOn_compact (μ := volume) isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have havg := setIntegral_mono_on (integrableOn_const (C := g t) (by simp [Real.volume_Ioo]))
    (hiG.add (integrableOn_const (C := B) (by simp [Real.volume_Ioo]))) measurableSet_Ioo hgB
  have hconst (r : ℝ) : (∫ _ in Ioo 0 h, r) = h * r := by
    simp [hh.le, smul_eq_mul]
  change (∫ _ in Ioo 0 h, g t) ≤ ∫ s in Ioo 0 h, g s + B at havg
  rw [integral_add hiG (integrableOn_const (by simp [Real.volume_Ioo])), hconst, hconst] at havg
  change g t ≤ ∫ s in Ioo 0 h, (h⁻¹ + 1) * g s + p s
  rw [integral_add (hiG.const_mul _) hiP, integral_const_mul]
  have hB : B = (∫ s in Ioo 0 h, g s) + ∫ s in Ioo 0 h, p s := integral_add hiG hiP
  calc
    g t ≤ ((∫ s in Ioo 0 h, g s) + h * B) / h :=
      (le_div_iff₀ hh).2 (by simpa [mul_comm] using havg)
    _ = _ := by rw [hB]; field_simp; ring

private theorem collar_push_bounds {D : Set (Point d)} {n : Point d → Point d}
    {a ρ c C : ℝ} (haρ : a ≤ ρ) (hc : 0 < c)
    {J : Point d × ℝ → ℝ}
    (hJ : ∀ z ∈ frontier D ×ˢ Ioo 0 ρ, c ≤ J z ∧ J z ≤ C)
    (hmap : let P := (domainSurface D).prod (volume.restrict (Ioo 0 a))
            let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
            AEMeasurable Φ P ∧ Measure.map Φ (P.withDensity (fun z => ENNReal.ofReal (J z))) =
              volume.restrict (boundaryStrip D a)) :
    let P := (domainSurface D).prod (volume.restrict (Ioo 0 a))
    let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
    Measure.map Φ P ≤ ENNReal.ofReal c⁻¹ • volume.restrict (boundaryStrip D a) ∧
    volume.restrict (boundaryStrip D a) ≤ ENNReal.ofReal C • Measure.map Φ P := by
  intro P Φ
  let W := fun z => ENNReal.ofReal (J z)
  have hp : ∀ᵐ z ∂P, z ∈ frontier D ×ˢ Ioo 0 a := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (isClosed_frontier.measurableSet.prod measurableSet_Ioo)).2
    exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun y hy =>
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ⟨hy, ht⟩
  have hJ' := hp.mono fun z hz => hJ z ⟨hz.1, hz.2.1, hz.2.2.trans_le haρ⟩
  have hlo : ENNReal.ofReal c • P ≤ P.withDensity W := by
    rw [← withDensity_const]
    exact withDensity_mono (hJ'.mono fun _ hz => ENNReal.ofReal_le_ofReal hz.1)
  have hhi : P.withDensity W ≤ ENNReal.ofReal C • P := by
    rw [← withDensity_const]
    exact withDensity_mono (hJ'.mono fun _ hz => ENNReal.ofReal_le_ofReal hz.2)
  have hΦ : AEMeasurable Φ P := hmap.1
  have hΦW := hΦ.mono_ac (withDensity_absolutelyContinuous P W)
  have hcmp (k : ℝ) (s : Set (Point d)) (hs : MeasurableSet s) :
      (ENNReal.ofReal k • Measure.map Φ P) s = (ENNReal.ofReal k • P) (Φ ⁻¹' s) := by
    rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hΦ hs, Measure.smul_apply]
  have hpush : ENNReal.ofReal c • Measure.map Φ P ≤ volume.restrict (boundaryStrip D a) := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [hcmp c s hs, ← hmap.2, Measure.map_apply_of_aemeasurable hΦW hs]
    exact hlo _
  refine ⟨?_, ?_⟩
  · calc
      Measure.map Φ P = ENNReal.ofReal c⁻¹ • (ENNReal.ofReal c • Measure.map Φ P) := by
        rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_smul]
      _ ≤ _ := fun s => by
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact hpush s
  · apply Measure.le_iff.mpr
    intro s hs
    rw [hcmp C s hs, ← hmap.2, Measure.map_apply_of_aemeasurable hΦW hs]
    exact hhi _

private theorem normLp_two_sq {E : Type} [NormedAddCommGroup E]
    {f : Point d → E} {μ : Measure (Point d)} (hf : MemLp f 2 μ) :
    normLp 2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have htwo : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, htwo, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness)
    hf.aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem ray_closed_path {D : Set (Point d)} {n : Point d → Point d} {h ρ : ℝ}
    (hhρ : h < ρ)
    (himage : (fun z : Point d × ℝ => collarPoint n z.1 z.2) '' (frontier D ×ˢ Ioo 0 ρ) =
      boundaryStrip D ρ) {y : Point d} (hy : y ∈ frontier D) :
    MapsTo (collarPoint n y) (Icc 0 h) (closure D) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa [collarPoint] using frontier_subset_closure hy
  · apply subset_closure
    have hx : collarPoint n y t ∈ boundaryStrip D ρ := by
      rw [← himage]
      exact ⟨(y, t), ⟨hy, ht0, ht.2.trans_lt hhρ⟩, rfl⟩
    exact hx.1

private theorem ray_envelope {D : Set (Point d)} {n : Point d → Point d}
    [SFinite (domainSurface D)] {v : Point d → F} {h ρ c : ℝ} (hh : 0 < h) (hhρ : h < ρ) (hc : 0 < c)
    (hn : ∀ y ∈ frontier D, ‖n y‖ = 1)
    (himage : (fun z : Point d × ℝ => collarPoint n z.1 z.2) '' (frontier D ×ˢ Ioo 0 ρ) =
      boundaryStrip D ρ)
    (hv : SmoothNear (closure D) v)
    (hvb : MemLp v 2 (volume.restrict D))
    (hdb : MemLp (fun x => fderiv ℝ v x) 2 (volume.restrict D))
    (hmap : let P := (domainSurface D).prod (volume.restrict (Ioo 0 h))
            let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
            AEMeasurable Φ P ∧
              Measure.map Φ P ≤ ENNReal.ofReal c⁻¹ • volume.restrict (boundaryStrip D h)) :
    ∃ H : Point d → ℝ, Integrable H (domainSurface D) ∧
      (∀ y ∈ frontier D, ∀ t ∈ Icc 0 h, ‖v (collarPoint n y t)‖ ^ 2 ≤ H y) ∧
      (∫ y, H y ∂domainSurface D) ≤ c⁻¹ * (h⁻¹ + 1) *
        (normLp 2 (volume.restrict D) v ^ 2 +
          normLp 2 (volume.restrict D) (fun x => fderiv ℝ v x) ^ 2) := by
  let L := fun x => (h⁻¹ + 1) * ‖v x‖ ^ 2 + ‖fderiv ℝ v x‖ ^ 2
  let τ := volume.restrict (Ioo 0 h)
  let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
  let P := (domainSurface D).prod τ
  let μ := volume.restrict D
  have hL0 : ∀ x, 0 ≤ L x := fun _ => by dsimp [L]; positivity
  have hA := hvb.integrable_norm_pow (p := 2) (by decide)
  have hB := hdb.integrable_norm_pow (p := 2) (by decide)
  have hL : Integrable L μ := (hA.const_mul _).add hB
  have hle : Measure.map Φ P ≤ ENNReal.ofReal c⁻¹ • μ := hmap.2.trans
    (fun s => by
      simp only [Measure.smul_apply, smul_eq_mul, μ]
      have hsub : boundaryStrip D h ⊆ D := fun _ hx => hx.1
      have hres : volume.restrict (boundaryStrip D h) ≤ volume.restrict D :=
        Measure.restrict_mono hsub le_rfl
      gcongr)
  have hLi := hL.smul_measure (c := ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top
  have hLm := hLi.mono_measure hle
  have hLP := hLm.comp_aemeasurable hmap.1
  refine ⟨fun y => ∫ t, L (Φ (y, t)) ∂τ, hLP.integral_prod_left, ?_, ?_⟩
  · obtain ⟨U, hU, hsub, hv⟩ := hv
    intro y hy t ht
    exact ray_average hU hv (hn y hy) hh
      (fun _ hs => hsub (ray_closed_path hhρ himage hy hs)) ht
  · change (∫ y, ∫ t, (L ∘ Φ) (y, t) ∂τ ∂domainSurface D) ≤ _
    have hm : (∫ x, L x ∂Measure.map Φ P) = ∫ z, (L ∘ Φ) z ∂P :=
      integral_map hmap.1 hLm.aestronglyMeasurable
    rw [← integral_prod _ hLP, ← hm]
    calc
      _ ≤ ∫ x, L x ∂ENNReal.ofReal c⁻¹ • μ :=
        integral_mono_measure hle (ae_of_all _ hL0) hLi
      _ = c⁻¹ * ((h⁻¹ + 1) * normLp 2 μ v ^ 2 +
          normLp 2 μ (fun x => fderiv ℝ v x) ^ 2) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
          normLp_two_sq hvb, normLp_two_sq hdb]
        change c⁻¹ * (∫ x, (h⁻¹ + 1) * ‖v x‖ ^ 2 + ‖fderiv ℝ v x‖ ^ 2 ∂μ) = _
        rw [integral_add (hA.const_mul _) hB, integral_const_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        have hb0 : 0 ≤ normLp 2 μ (fun x => fderiv ℝ v x) ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg (inv_nonneg.mpr hh.le) hb0]

omit [InnerProductSpace ℝ F] in
private theorem strip_integral_bound {D : Set (Point d)} {n : Point d → Point d}
    [SFinite (domainSurface D)] {v : Point d → F} {H : Point d → ℝ} {a h c C : ℝ} (ha : 0 < a) (hah : a ≤ h)
    (hC : 0 ≤ C) (hH : Integrable H (domainSurface D))
    (hray : ∀ y ∈ frontier D, ∀ t ∈ Icc 0 h, ‖v (collarPoint n y t)‖ ^ 2 ≤ H y)
    (hvb : MemLp v 2 (volume.restrict (boundaryStrip D a)))
    (hmap : let P := (domainSurface D).prod (volume.restrict (Ioo 0 a))
            let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
            AEMeasurable Φ P ∧
              volume.restrict (boundaryStrip D a) ≤ ENNReal.ofReal C • Measure.map Φ P)
    (hback : let P := (domainSurface D).prod (volume.restrict (Ioo 0 a))
             let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
             Measure.map Φ P ≤ ENNReal.ofReal c⁻¹ • volume.restrict D)
    (hglobal : MemLp v 2 (volume.restrict D)) :
    normLp 2 (volume.restrict (boundaryStrip D a)) v ^ 2 ≤
      C * a * ∫ y, H y ∂domainSurface D := by
  let τ := volume.restrict (Ioo 0 a)
  let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
  let P := (domainSurface D).prod τ
  let A := fun x => ‖v x‖ ^ 2
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hA := hglobal.integrable_norm_pow (p := 2) (by decide)
  have hAi : Integrable A (Measure.map Φ P) :=
    (hA.smul_measure ENNReal.ofReal_ne_top).mono_measure hback
  have hAP := hAi.comp_aemeasurable hmap.1
  have hHP := hH.comp_fst τ
  have hbound : ∀ᵐ z ∂P, A (Φ z) ≤ H z.1 := by
    have hp : ∀ᵐ z ∂P, z ∈ frontier D ×ˢ Ioo 0 a := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem
        (isClosed_frontier.measurableSet.prod measurableSet_Ioo)).2
      exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun y hy =>
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ⟨hy, ht⟩
    exact hp.mono fun z hz => hray z.1 hz.1 z.2 ⟨hz.2.1.le, hz.2.2.le.trans hah⟩
  rw [normLp_two_sq hvb]
  calc
    _ ≤ ∫ x, A x ∂ENNReal.ofReal C • Measure.map Φ P :=
      integral_mono_measure hmap.2 (ae_of_all _ fun _ => sq_nonneg _) (hAi.smul_measure ENNReal.ofReal_ne_top)
    _ = C * (∫ z, A (Φ z) ∂P) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, integral_map hmap.1 hAi.aestronglyMeasurable, smul_eq_mul]
    _ ≤ C * (∫ z, H z.1 ∂P) := mul_le_mul_of_nonneg_left (integral_mono_ae hAP hHP hbound) hC
    _ = _ := by
      rw [integral_prod _ hHP]
      simp [τ, ha.le, smul_eq_mul, integral_const_mul, mul_assoc]

private theorem surface_locally_finite {Ω : Domain d} (hd : 2 ≤ d)
    {D : Set (Point d)} {n : Point d → Point d} (hD : InDomainClass Ω D n) :
    IsLocallyFiniteMeasure (domainSurface D) := by
  obtain ⟨C, _, H⟩ := DomainSurfaceBall.proof Ω hd
  exact ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    (H D n hD x 1 one_pos).trans_lt ENNReal.ofReal_lt_top⟩⟩

private theorem reference_member (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

/-- The variable-width estimate of SLN L2222–2260 on the fixed-scale domain class. -/
public theorem DomainStripL2.proof : DomainStripL2.Stmt := by
  intro d Ω hd
  obtain ⟨ρ, c, C, hρ, _, hc, hcC, hcollar⟩ := DomainCollar.proof Ω hd
  let h := ρ / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hhρ : h < ρ := by dsimp [h]; linarith
  have hC : 0 < C := hc.trans_le hcC
  let K := C * (c⁻¹ * (h⁻¹ + 1)) + h⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro D n hD F _ _ _ v hv hvb hdb a ha
  let : IsLocallyFiniteMeasure (domainSurface D) := surface_locally_finite hd hD
  obtain ⟨_, _, _, _, hn, _⟩ := DomainClassBasic.proof Ω D n hd hD
  obtain ⟨J, _, hJ, _, himage, _, hmap⟩ := hcollar D n hD
  let μ := volume.restrict D
  let μa := volume.restrict (boundaryStrip D a)
  have hsub : μa ≤ μ := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have hva := hvb.mono_measure hsub
  refine ⟨by simpa [exponent] using hva, ?_⟩
  let A := normLp 2 μ v
  let B := normLp 2 μ (fun x => fderiv ℝ v x)
  have hA : 0 ≤ A := lpNorm_nonneg
  have hB : 0 ≤ B := lpNorm_nonneg
  have hsq : normLp 2 μa v ^ 2 ≤ K * a * (A ^ 2 + B ^ 2) := by
    by_cases hah : a ≤ h
    · have hmh := hmap h hh hhρ.le
      have hch := (collar_push_bounds hhρ.le hc hJ hmh).1
      obtain ⟨H, hH, hray, hHbound⟩ := ray_envelope hh hhρ hc
        (fun y hy => (hn y hy).1) himage hv hvb hdb ⟨hmh.1, hch⟩
      have hma := hmap a ha (hah.trans hhρ.le)
      obtain ⟨hlow, hupp⟩ := collar_push_bounds (hah.trans hhρ.le) hc hJ hma
      have hback : Measure.map (fun z : Point d × ℝ => collarPoint n z.1 z.2)
          ((domainSurface D).prod (volume.restrict (Ioo 0 a))) ≤ ENNReal.ofReal c⁻¹ • μ :=
        hlow.trans (fun s => by
          simp only [Measure.smul_apply, smul_eq_mul]
          gcongr)
      calc
        _ ≤ C * a * ∫ y, H y ∂domainSurface D :=
          strip_integral_bound ha hah hC.le hH hray hva ⟨hma.1, hupp⟩ hback hvb
        _ ≤ C * a * (c⁻¹ * (h⁻¹ + 1) * (A ^ 2 + B ^ 2)) :=
          mul_le_mul_of_nonneg_left hHbound (by positivity)
        _ ≤ _ := by
          dsimp [K]
          nlinarith [mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) ha.le)
            (add_nonneg (sq_nonneg A) (sq_nonneg B))]
    · have hbig : 1 ≤ h⁻¹ * a := by rw [← div_eq_inv_mul, le_div_iff₀ hh]; linarith
      have hmon : normLp 2 μa v ^ 2 ≤ A ^ 2 := by
        rw [normLp_two_sq hva, show A ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ from normLp_two_sq hvb]
        exact integral_mono_measure hsub (ae_of_all _ fun _ => sq_nonneg _)
          (hvb.integrable_norm_pow (p := 2) (by decide))
      refine hmon.trans ?_
      calc
        A ^ 2 ≤ (h⁻¹ * a) * A ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hbig
        _ ≤ K * a * (A ^ 2 + B ^ 2) := by
          have hk' : h⁻¹ ≤ K := by dsimp [K]; linarith [show 0 ≤ C * (c⁻¹ * (h⁻¹ + 1)) by positivity]
          gcongr
          exact le_add_of_nonneg_right (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt ha.le]
  exact hsq.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hA hB]) (by positivity))

private theorem memLp_compact_restrict {E : Type} [NormedAddCommGroup E]
    {D K : Set (Point d)} {f : Point d → E} (hD : MeasurableSet D)
    (hK : IsCompact K) (hDK : D ⊆ K) (hf : ContinuousOn f K) :
    MemLp f 2 (volume.restrict D) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hDK).trans_lt hK.measure_lt_top).ne
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono hDK).aestronglyMeasurable hD) M
    ((ae_restrict_mem hD).mono fun x hx => hM x (hDK hx))

omit [InnerProductSpace ℝ F] in
private theorem ray_sup_measurable {D U : Set (Point d)} {n : Point d → Point d}
    {v : Point d → F} {h : ℝ} (hv : ContinuousOn v U) (hn : ContinuousOn n (frontier D))
    (hp : ∀ t ∈ Icc 0 h, MapsTo (fun y => collarPoint n y t) (frontier D) U)
    (hb : ∀ y : frontier D, BddAbove
      ((fun t => ‖v (collarPoint n y t)‖ ^ 2) '' Icc 0 h)) :
    AEStronglyMeasurable (fun y => sSup ((fun t => ‖v (collarPoint n y t)‖ ^ 2) '' Icc 0 h))
      (domainSurface D) := by
  let S := frontier D
  let g := fun (y : Point d) (t : ℝ) => ‖v (collarPoint n y t)‖ ^ 2
  let R := fun y => sSup (g y '' Icc 0 h)
  have hcont (t : Icc (0 : ℝ) h) : Continuous (fun y : S => g y t) := by
    have hcurve : ContinuousOn (fun y => collarPoint n y t) S :=
      continuousOn_id.sub (hn.const_smul (t : ℝ))
    have hgc : ContinuousOn (fun y => g y t) S := (hv.comp hcurve (hp t t.property)).norm.pow 2
    exact hgc.domRestrict
  have heq (y : S) : (Set.range (fun t : Icc (0 : ℝ) h => g y t)) = g y '' Icc 0 h := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hg := lowerSemicontinuous_ciSup (f := fun t : Icc (0 : ℝ) h => fun y : S => g y t)
    (fun y => (heq y).symm ▸ hb y) (fun t => (hcont t).lowerSemicontinuous)
  have hm : Measurable (fun y : S => R y) := by simpa only [iSup, heq, R] using hg.measurable
  obtain ⟨R', hR', hR'e⟩ := MeasurableEmbedding.exists_measurable_extend
    (MeasurableEmbedding.subtype_coe (s := S) isClosed_frontier.measurableSet) hm
    (fun _ => inferInstance)
  have hfront : ∀ᵐ y ∂domainSurface D, y ∈ S := ae_restrict_mem isClosed_frontier.measurableSet
  exact hR'.aestronglyMeasurable.congr (hfront.mono fun y hy => congrFun hR'e ⟨y, hy⟩)

/-- The maximal value of a short normal ray, using the pointwise-depth bound of SLN L2234–2241. -/
public theorem CollarRayTrace.proof : CollarRayTrace.Stmt := by
  intro d Ω hd
  let D := Ω.interior
  let S := frontier D
  let n := Ω.normal
  have hD : InDomainClass Ω D n := reference_member Ω
  let : IsLocallyFiniteMeasure (domainSurface D) := surface_locally_finite hd hD
  obtain ⟨hopen, _, _, _, hn, _⟩ := DomainClassBasic.proof Ω D n hd hD
  obtain ⟨ρ, c, _, hρ, _, hc, _, hcollar⟩ := DomainCollar.proof Ω hd
  obtain ⟨_, _, hJ, _, himage, _, hmap⟩ := hcollar D n hD
  let h := ρ / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hhρ : h < ρ := by dsimp [h]; linarith
  refine ⟨h, hh, c⁻¹ * (h⁻¹ + 1), by positivity, ?_⟩
  intro F _ _ _ v hv
  obtain ⟨U, hU, hDU, hvU⟩ := hv
  have hK : IsCompact (closure D) := Ω.bounded.isCompact_closure
  have hvb := memLp_compact_restrict hopen.measurableSet hK subset_closure (hvU.continuousOn.mono hDU)
  have hdb := memLp_compact_restrict hopen.measurableSet hK subset_closure
    ((hvU.continuousOn_fderiv_of_isOpen hU (by simp)).mono hDU)
  have hm := hmap h hh hhρ.le
  obtain ⟨H, hH, hray, hHb⟩ := ray_envelope hh hhρ hc (fun y hy => (hn y hy).1) himage
    ⟨U, hU, hDU, hvU⟩ hvb hdb ⟨hm.1, (collar_push_bounds hhρ.le hc hJ hm).1⟩
  let g := fun (y : Point d) (t : ℝ) => ‖v (collarPoint n y t)‖ ^ 2
  let R := fun y => sSup (g y '' Icc 0 h)
  have hzero : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hbounded (y : S) : BddAbove (g y '' Icc 0 h) :=
    ⟨H y, by rintro _ ⟨t, ht, rfl⟩; exact hray y y.property t ht⟩
  have hR (y : S) : 0 ≤ R y ∧ R y ≤ H y := by
    refine ⟨(sq_nonneg _).trans (le_csSup (hbounded y) (mem_image_of_mem _ hzero)), ?_⟩
    apply csSup_le ⟨g y 0, mem_image_of_mem _ hzero⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hray y y.property t ht
  have hfront : ∀ᵐ y ∂domainSurface D, y ∈ S := ae_restrict_mem isClosed_frontier.measurableSet
  have hnc : ContinuousOn n S := by
    obtain ⟨Un, _, hSn, hnU⟩ := Ω.smoothNormal
    exact hnU.continuousOn.mono hSn
  have hpath : ∀ t ∈ Icc 0 h, MapsTo (fun y => collarPoint n y t) S U :=
    fun t ht y hy => hDU (ray_closed_path hhρ himage hy ht)
  have hRa : AEStronglyMeasurable R (domainSurface D) :=
    ray_sup_measurable hvU.continuousOn hnc hpath hbounded
  have hRI : Integrable R (domainSurface D) :=
    hH.mono' hRa (hfront.mono fun y hy => by
      rw [Real.norm_of_nonneg (hR ⟨y, hy⟩).1]; exact (hR ⟨y, hy⟩).2)
  exact ⟨hvb, hdb, hRI, (integral_mono_ae hRI hH (hfront.mono fun y hy => (hR ⟨y, hy⟩).2)).trans hHb⟩

section Reflection

open scoped Classical BigOperators

variable {m : ℕ}

private theorem grad_sub_on {u w : Field d m} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    gradVec (u - w) x = gradVec u x - gradVec w x := by
  apply WithLp.ofLp_injective 2
  funext i
  change (fderiv ℝ (u - w) x (basis i.1)) i.2 =
    (fderiv ℝ u x (basis i.1)) i.2 - (fderiv ℝ w x (basis i.1)) i.2
  rw [fderiv_sub hu hw]
  rfl

private theorem glued_weak_gradient {Ω : Domain d} (hd : 2 ≤ d)
    (hD : InDomainClass Ω Ω.interior Ω.normal) {g H : Field d m}
    (hg : ContDiff ℝ ∞ g) (hH : ContDiff ℝ ∞ H) (hface : EqOn g H (frontier Ω.interior))
    (hV : MemLp (Ω.interior.piecewise g H) 2 volume)
    (hW : MemLp (Ω.interior.piecewise (gradVec g) (gradVec H)) 2 volume) :
    HasWeakGradientOn univ (Ω.interior.piecewise g H)
      (Ω.interior.piecewise (gradVec g) (gradVec H)) := by
  classical
  let D := Ω.interior
  let V := D.piecewise g H
  let W := D.piecewise (gradVec g) (gradVec H)
  simp only [HasWeakGradientOn, Measure.restrict_univ]
  refine ⟨hV, hW, ?_⟩
  intro i φ hφ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Point d)).mp hφ.2.1.isBounded
  let r := max R 1
  let B := Metric.ball (0 : Point d) r
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hφB : EnergyTest .dirichlet B φ :=
    ⟨hφ.1, hφ.2.1, fun _ => hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let u := g - H
  have hu : ContDiff ℝ ∞ u := hg.sub hH
  have huz : EqOn u 0 (frontier D) := fun x hx => sub_eq_zero.mpr (hface hx)
  have hloc := (SmoothLocalEnergy.proof Ω D Ω.normal hd hD .dirichlet u
    ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩ (fun _ => huz) 0 r hr).2 rfl
  have hlocH := (SmoothLocalEnergy.proof Ω univ (fun _ => 0) hd (Or.inr (Or.inr rfl))
    .conormal H ⟨univ, isOpen_univ, subset_univ _, hH.contDiffOn⟩ (by simp) 0 r hr).1
  rw [univ_inter] at hlocH
  obtain ⟨ha, hb, he⟩ := hloc.2.2 i φ hφB
  obtain ⟨haH, hbH, heH⟩ := hlocH.2.2 i φ hφB
  have hval : ∀ x, V x = D.indicator u x + H x := by
    intro x
    by_cases hx : x ∈ D <;> simp [V, u, hx]
  have hgrad : ∀ x, fluxRow W i x = fluxRow (D.indicator (gradVec u)) i x +
      fluxRow (gradVec H) i x := by
    intro x
    have his := grad_sub_on (hg.differentiable (by simp) x) (hH.differentiable (by simp) x)
    apply WithLp.ofLp_injective 2
    funext α
    change W x (i, α) = D.indicator (gradVec u) x (i, α) + gradVec H x (i, α)
    by_cases hx : x ∈ D <;> simp [W, hx, u, his]
  let a := fun x => inner ℝ (V x) (derivCoord i φ x)
  let b := fun x => inner ℝ (fluxRow W i x) (φ x)
  have hza (x : Point d) (hx : x ∉ B) : a x = 0 := by
    have hz : derivCoord i φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hφB.2.2 rfl (tsupport_fderiv_apply_subset ℝ _ ht)))
    simp [a, hz]
  have hzb (x : Point d) (hx : x ∉ B) : b x = 0 := by
    have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hφB.2.2 rfl ht))
    simp [b, hz]
  have ea : a = (fun x => inner ℝ (D.indicator u x) (derivCoord i φ x)) +
      (fun x => inner ℝ (H x) (derivCoord i φ x)) := by
    funext x
    exact (congrArg (fun z => inner ℝ z (derivCoord i φ x)) (hval x)).trans (inner_add_left ..)
  have eb : b = (fun x => inner ℝ (fluxRow (D.indicator (gradVec u)) i x) (φ x)) +
      (fun x => inner ℝ (fluxRow (gradVec H) i x) (φ x)) := by
    funext x
    exact (congrArg (fun z => inner ℝ z (φ x)) (hgrad x)).trans (inner_add_left ..)
  have hai : IntegrableOn a B volume := ea.symm ▸ ha.add haH
  have hbi : IntegrableOn b B volume := eb.symm ▸ hb.add hbH
  refine ⟨hai.integrable_of_forall_notMem_eq_zero hza, hbi.integrable_of_forall_notMem_eq_zero hzb, ?_⟩
  change (∫ x, a x) = -(∫ x, b x)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hza,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzb]
  rw [show a = _ from ea, show b = _ from eb, integral_add' ha haH, integral_add' hb hbH, he, heH]
  ring

private def packGradient : (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) :=
  (EuclideanSpace.equiv (ι := Fin d × Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.2).comp
      (ContinuousLinearMap.apply ℝ (Value m) (basis i.1)))

private theorem pack_sq (L : Point d →L[ℝ] Value m) :
    ‖packGradient L‖ ^ 2 = ∑ i : Fin d, ‖L (basis i)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem pack_norm_le (L : Point d →L[ℝ] Value m) :
    ‖packGradient L‖ ≤ ((d : ℝ) + 1) * ‖L‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [pack_sq]
  have hi (i : Fin d) : ‖L (basis i)‖ ≤ ‖L‖ := by
    simpa [basis, PiLp.norm_single] using L.le_opNorm (basis i)
  calc
    _ ≤ ∑ _ : Fin d, ‖L‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_pow]
      gcongr
      nlinarith [sq_nonneg (d : ℝ)]

private theorem op_norm_le_pack (L : Point d →L[ℝ] Value m) :
    ‖L‖ ≤ (d : ℝ) * ‖packGradient L‖ := by
  have hrow (i : Fin d) : ‖L (basis i)‖ ≤ ‖packGradient L‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [pack_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖L (basis j)‖) (Finset.mem_univ i)
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hrepr : ∑ i : Fin d, x i • basis i = x := by
    simpa only [basis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  calc
    ‖L x‖ = ‖∑ i : Fin d, x i • L (basis i)‖ := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ i : Fin d, ‖x i • L (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖x‖ * ‖packGradient L‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (hrow i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_left_comm, mul_comm]

private theorem smoothly_localize {K : Set (Point d)} (hK : IsCompact K)
    {v : Field d m} (hv : SmoothNear K v) :
    ∃ g : Field d m, ContDiff ℝ ∞ g ∧ EqOn g v K := by
  obtain ⟨U, hU, hKU, hv⟩ := hv
  obtain ⟨B, hB, hKB, hBU, _⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, _, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hB hK.isClosed hKB
  have hts : tsupport χ ⊆ U := by rwa [tsupport, hs]
  refine ⟨fun x => χ x • v x, contDiff_iff_contDiffAt.2 ?_, fun x hx => by simp [(hone x).1 hx]⟩
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hv.contDiffAt (hU.mem_nhds hx))
  · apply (contDiff_const (c := (0 : Value m))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (show x ∉ tsupport χ from
      fun h => hx (hts h))] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private theorem cutoff_deriv_bound (b : ContDiffBump (0 : ℝ)) :
    ∃ M ≥ (0 : ℝ), ∀ s, ‖fderiv ℝ (b : ℝ → ℝ) s‖ ≤ M := by
  obtain ⟨M, hM⟩ := b.hasCompactSupport.exists_bound_of_continuousOn
    (((b.contDiff (n := ⊤)).continuous_fderiv (by simp)).continuousOn)
  refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ tsupport (b : ℝ → ℝ)
  · exact (hM s hs).trans (le_max_left _ _)
  · have hz := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (b : ℝ → ℝ))
      (fun h => hs (tsupport_fderiv_subset ℝ h))
    simp [hz]

private theorem mirror_push_le {S E D : Set (Point d)} {R : Point d → Point d} {C : ℝ}
    (hS : IsOpen S) (hE : MeasurableSet E) (hES : E ⊆ S)
    (hR : ContDiffOn ℝ ∞ R S) (hinj : InjOn R E) (hinto : MapsTo R E D)
    (hC : 0 < C) (hj : ∀ x ∈ E, C⁻¹ ≤ |(fderiv ℝ R x).det|) :
    AEMeasurable R (volume.restrict E) ∧
    Measure.map R (volume.restrict E) ≤ ENNReal.ofReal C • volume.restrict D := by
  let μ : Measure (Point d) := volume.restrict E
  let J := fun x => ENNReal.ofReal |(fderiv ℝ R x).det|
  have hmap : Measure.map R (μ.withDensity J) = volume.restrict (R '' E) :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume hE.nullMeasurableSet
      (fun x hx => ((hR.contDiffAt (hS.mem_nhds (hES hx))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj
  have ha : AEMeasurable R μ := ((hR.continuousOn.mono hES).aestronglyMeasurable hE).aemeasurable
  have hb := ha.mono_ac (withDensity_absolutelyContinuous μ J)
  have hlo : ENNReal.ofReal C⁻¹ • μ ≤ μ.withDensity J := by
    rw [← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hE).mono fun x hx => ENNReal.ofReal_le_ofReal (hj x hx))
  have hle : ENNReal.ofReal C⁻¹ • Measure.map R μ ≤ volume.restrict D := by
    refine (Measure.le_iff.mpr ?_ : ENNReal.ofReal C⁻¹ • Measure.map R μ ≤ volume.restrict (R '' E)).trans
      (Measure.restrict_mono (image_subset_iff.2 hinto) le_rfl)
    intro s hs
    rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable ha hs, ← hmap,
      Measure.map_apply_of_aemeasurable hb hs, ← Measure.smul_apply]
    exact hlo _
  refine ⟨ha, ?_⟩
  calc
    Measure.map R μ = ENNReal.ofReal C • (ENNReal.ofReal C⁻¹ • Measure.map R μ) := by
      rw [smul_smul, ← ENNReal.ofReal_mul hC.le, mul_inv_cancel₀ hC.ne',
        ENNReal.ofReal_one, one_smul]
    _ ≤ _ := fun s => by
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
      exact hle s

private theorem cutoff_reflected_branch
    {D S : Set (Point d)} {t : Point d → ℝ} {R : Point d → Point d}
    {ρ M C : ℝ} (hS : IsOpen S)
    (hSK : Metric.cthickening (ρ / 2) (frontier D) ⊆ S)
    (hK : IsCompact (frontier D)) (ht : ContDiffOn ℝ ∞ t S) (hR : ContDiffOn ℝ ∞ R S)
    (hdist : ∀ x ∈ S, Metric.infEDist x (frontier D) ≤ ENNReal.ofReal |t x|)
    (hface : ∀ x ∈ frontier D, x ∈ S ∧ t x = 0 ∧ R x = x)
    (hdt : ∀ x ∈ S, ‖fderiv ℝ t x‖ = 1) (hdR : ∀ x ∈ S, ‖fderiv ℝ R x‖ ≤ C)
    (b : ContDiffBump (0 : ℝ)) (hbr : b.rOut = ρ / 2)
    (hb' : ∀ s, ‖fderiv ℝ (b : ℝ → ℝ) s‖ ≤ M)
    {g : Field d m} (hg : ContDiff ℝ ∞ g) :
    ∃ H : Field d m, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ S ∧
      EqOn H g (frontier D) ∧ ∀ x ∈ S,
        ‖H x‖ ≤ ‖g (R x)‖ ∧
        ‖fderiv ℝ H x‖ ≤ C * ‖fderiv ℝ g (R x)‖ + M * ‖g (R x)‖ := by
  let K := Metric.cthickening (ρ / 2) (frontier D)
  let A := fun x => b (t x) • g (R x)
  let H := S.indicator A
  have hsupp : tsupport H ⊆ K := by
    apply closure_minimal _ Metric.isClosed_cthickening
    intro x hx
    by_contra h
    apply hx
    by_cases hxS : x ∈ S
    · change S.indicator A x = 0
      rw [indicator_of_mem hxS]
      have hdist' : ENNReal.ofReal (ρ / 2) < ENNReal.ofReal |t x| :=
        (lt_of_not_ge (fun hle => h (Metric.mem_cthickening_iff.2 hle))).trans_le (hdist x hxS)
      have hbt : b (t x) = 0 := by
        apply b.zero_of_le_dist
        rw [hbr, Real.dist_eq, sub_zero]
        by_contra! hle
        exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle.le)) hdist'
      simp [A, hbt]
    · exact indicator_of_notMem hxS _
  have hA : ContDiffOn ℝ ∞ A S :=
    (b.contDiff.comp_contDiffOn ht).smul (hg.comp_contDiffOn hR)
  have he (x : Point d) (hx : x ∈ S) : H =ᶠ[𝓝 x] A :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono fun y hy => indicator_of_mem hy _
  refine ⟨H, contDiff_iff_contDiffAt.2 ?_,
    (hK.cthickening (r := ρ / 2)).of_isClosed_subset (isClosed_tsupport H) hsupp,
    hsupp.trans hSK, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · exact (hA.contDiffAt (hS.mem_nhds hx)).congr_of_eventuallyEq (he x hx)
    · exact (contDiff_const (c := (0 : Value m))).contDiffAt.congr_of_eventuallyEq
        ((show ∀ᶠ y in 𝓝 x, y ∉ tsupport H from
          (isClosed_tsupport H).isOpen_compl.mem_nhds
            (show x ∉ tsupport H from fun hm => hx (hSK (hsupp hm)))).mono
          fun _ hy => image_eq_zero_of_notMem_tsupport hy)
  · intro x hx
    obtain ⟨hs, hz, hr⟩ := hface x hx
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [H, A, hs, hz, hr, hb0]
  · intro x hx
    have hval : ‖b (t x)‖ ≤ 1 := by rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one
    refine ⟨?_, ?_⟩
    · rw [show H x = A x from indicator_of_mem hx _, show A x = b (t x) • g (R x) from rfl,
        norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hval
    · have ht' := (ht.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
      have hR' := (hR.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
      have hbF := (b.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp) (t x)).hasFDerivAt.comp x ht'.hasFDerivAt
      have hgF := (hg.differentiable (by simp) (R x)).hasFDerivAt.comp x hR'.hasFDerivAt
      rw [(he x hx).fderiv_eq]
      change ‖fderiv ℝ ((b : ℝ → ℝ) ∘ t • g ∘ R) x‖ ≤ _
      rw [(hbF.smul hgF).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      have hbnd := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ (b : ℝ → ℝ) (t x)) (fderiv ℝ t x)
      rw [hdt x hx, mul_one] at hbnd
      have hgnd := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (R x)) (fderiv ℝ R x)
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) hval).trans
          (hgnd.trans (by rw [mul_comm C]; gcongr; exact hdR x hx)))
        (mul_le_mul_of_nonneg_right (hbnd.trans (hb' (t x))) (norm_nonneg _))

private theorem piecewise_square_integral {D S : Set (Point d)} (hD : IsOpen D)
    (hS : MeasurableSet S) (hfront : volume (frontier D) = 0)
    {E : Type} [NormedAddCommGroup E] {g H : Point d → E}
    (hg : MemLp g 2 (volume.restrict D)) (hH : MemLp H 2 volume)
    (hzero : EqOn H 0 Sᶜ) :
    normLp 2 volume (D.piecewise g H) ^ 2 =
      normLp 2 (volume.restrict D) g ^ 2 + ∫ x in S \ closure D, ‖H x‖ ^ 2 := by
  let T := S \ closure D
  have hT : MeasurableSet T := hS.diff isClosed_closure.measurableSet
  have hv := hg.piecewise hD.measurableSet (hH.mono_measure Measure.restrict_le_self)
  have hag := hg.integrable_norm_pow (p := 2) (by decide)
  have haH := (hH.mono_measure (Measure.restrict_le_self (s := T))).integrable_norm_pow
    (p := 2) (by decide)
  rw [normLp_two_sq hv, normLp_two_sq hg]
  have hsplit : (fun x => ‖D.piecewise g H x‖ ^ 2) =ᵐ[volume]
      fun x => D.indicator (fun y => ‖g y‖ ^ 2) x + T.indicator (fun y => ‖H y‖ ^ 2) x := by
    have haf : ∀ᵐ x ∂(volume : Measure (Point d)), x ∉ frontier D := by
      rw [ae_iff]
      simpa using hfront
    filter_upwards [haf] with x hx
    by_cases hxd : x ∈ D
    · have hxt : x ∉ T := fun h => h.2 (subset_closure hxd)
      simp [hxd, hxt]
    · have hxc : x ∉ closure D := by
        intro h
        apply hx
        rw [frontier, hD.interior_eq]
        exact ⟨h, hxd⟩
      by_cases hxs : x ∈ S
      · have hxt : x ∈ T := ⟨hxs, hxc⟩
        simp [hxd, hxt]
      · have hxt : x ∉ T := fun h => hxs h.1
        simp [hxd, hxt, hzero hxs]
  rw [integral_congr_ae hsplit, integral_add (IntegrableOn.integrable_indicator hag hD.measurableSet) (IntegrableOn.integrable_indicator haH hT),
    integral_indicator hD.measurableSet, integral_indicator hT]

private theorem reflected_square_estimate {D T : Set (Point d)} (hT : MeasurableSet T)
    {R : Point d → Point d} {g H : Field d m} {C P : ℝ}
    (hC : 0 ≤ C)
    (hmap : AEMeasurable R (volume.restrict T) ∧
      Measure.map R (volume.restrict T) ≤ ENNReal.ofReal C • volume.restrict D)
    (hg : MemLp g 2 (volume.restrict D)) (hg' : MemLp (gradVec g) 2 (volume.restrict D))
    (hH : MemLp H 2 volume) (hH' : MemLp (gradVec H) 2 volume)
    (hv : ∀ x ∈ T, ‖H x‖ ≤ ‖g (R x)‖)
    (hd : ∀ x ∈ T, ‖gradVec H x‖ ≤ P * (‖g (R x)‖ + ‖gradVec g (R x)‖)) :
    (∫ x in T, ‖H x‖ ^ 2) + (∫ x in T, ‖gradVec H x‖ ^ 2) ≤ C * (1 + 2 * P ^ 2) *
      (normLp 2 (volume.restrict D) g ^ 2 + normLp 2 (volume.restrict D) (gradVec g) ^ 2) := by
  let L := fun x => ‖g x‖ ^ 2 + ‖gradVec g x‖ ^ 2
  let B := 1 + 2 * P ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hi := hg.integrable_norm_pow (p := 2) (by decide)
  have hi' := hg'.integrable_norm_pow (p := 2) (by decide)
  have hL : Integrable L (volume.restrict D) := hi.add hi'
  have hLC := hL.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hLR := hLC.mono_measure hmap.2
  have hHA := (hH.mono_measure (Measure.restrict_le_self (s := T))).integrable_norm_pow
    (p := 2) (by decide)
  have hHB := (hH'.mono_measure (Measure.restrict_le_self (s := T))).integrable_norm_pow
    (p := 2) (by decide)
  rw [← integral_add hHA hHB]
  calc
    _ ≤ ∫ x in T, B * L (R x) := by
      apply integral_mono_ae (hHA.add hHB) ((hLR.comp_aemeasurable hmap.1).const_mul B)
      refine (ae_restrict_mem hT).mono fun x hx => ?_
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hv x hx) 2
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hd x hx) 2
      let u := ‖g (R x)‖
      let w := ‖gradVec g (R x)‖
      have h₃ : (u + w) ^ 2 ≤ 2 * (u ^ 2 + w ^ 2) := by nlinarith [sq_nonneg (u - w)]
      have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg P)
      rw [mul_pow] at h₂
      change ‖H x‖ ^ 2 + ‖gradVec H x‖ ^ 2 ≤ (1 + 2 * P ^ 2) * (u ^ 2 + w ^ 2)
      linarith only [h₁, h₂, h₄, sq_nonneg w]
    _ = B * ∫ y, L y ∂Measure.map R (volume.restrict T) := by
      rw [integral_const_mul, integral_map hmap.1 hLR.aestronglyMeasurable]
    _ ≤ B * ∫ y, L y ∂ENNReal.ofReal C • volume.restrict D :=
      mul_le_mul_of_nonneg_left (integral_mono_measure hmap.2
        (ae_of_all _ fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hLC) hB
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, normLp_two_sq hg, normLp_two_sq hg']
      change B * (C * (∫ x in D, ‖g x‖ ^ 2 + ‖gradVec g x‖ ^ 2)) = _
      rw [integral_add hi hi']
      ring

private theorem gradient_continuous {g : Field d m} (hg : ContDiff ℝ ∞ g) :
    Continuous (gradVec g) := (packGradient (d := d) (m := m)).continuous.comp
      (hg.continuous_fderiv (by simp))

private theorem gradient_support {g : Field d m} : tsupport (gradVec g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro x hx
  by_contra hz
  have he : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hz (tsupport_fderiv_subset ℝ h))
  exact hx (show packGradient (fderiv ℝ g x) = 0 by rw [he, map_zero])

private theorem mirror_norm_sum {D S : Set (Point d)} (hD : IsOpen D) (hS : MeasurableSet S)
    (hfront : volume (frontier D) = 0)
    {g H : Field d m} (hg : MemLp g 2 (volume.restrict D))
    (hg' : MemLp (gradVec g) 2 (volume.restrict D))
    (hH : MemLp H 2 volume) (hH' : MemLp (gradVec H) 2 volume)
    (hcs : tsupport H ⊆ S) {K : ℝ} (hK : 0 ≤ K)
    (hbound : (∫ x in S \ closure D, ‖H x‖ ^ 2) +
        (∫ x in S \ closure D, ‖gradVec H x‖ ^ 2) ≤
      K * (normLp 2 (volume.restrict D) g ^ 2 + normLp 2 (volume.restrict D) (gradVec g) ^ 2)) :
    normLp 2 volume (D.piecewise g H) +
      normLp 2 volume (D.piecewise (gradVec g) (gradVec H)) ≤
      2 * Real.sqrt (1 + K) *
        (normLp 2 (volume.restrict D) g + normLp 2 (volume.restrict D) (gradVec g)) := by
  let a := normLp 2 (volume.restrict D) g
  let b := normLp 2 (volume.restrict D) (gradVec g)
  let A := normLp 2 volume (D.piecewise g H)
  let B := normLp 2 volume (D.piecewise (gradVec g) (gradVec H))
  have ha : 0 ≤ a := lpNorm_nonneg
  have hb : 0 ≤ b := lpNorm_nonneg
  have hAsq : A ^ 2 = a ^ 2 + ∫ x in S \ closure D, ‖H x‖ ^ 2 :=
    piecewise_square_integral hD hS hfront hg hH
      (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hcs h)))
  have hBsq : B ^ 2 = b ^ 2 + ∫ x in S \ closure D, ‖gradVec H x‖ ^ 2 :=
    piecewise_square_integral hD hS hfront hg' hH'
      (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hcs (gradient_support h))))
  have hs : A ^ 2 + B ^ 2 ≤ (Real.sqrt (1 + K) * (a + b)) ^ 2 := by
    calc
      _ ≤ (1 + K) * (a ^ 2 + b ^ 2) := by rw [hAsq, hBsq]; linarith [hbound]
      _ ≤ _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha hb]) (by positivity)
  have hAb : A ≤ Real.sqrt (1 + K) * (a + b) :=
    le_of_sq_le_sq (by linarith [sq_nonneg B, hs]) (by positivity)
  have hBb : B ≤ Real.sqrt (1 + K) * (a + b) :=
    le_of_sq_le_sq (by linarith [sq_nonneg A, hs]) (by positivity)
  change A + B ≤ 2 * Real.sqrt (1 + K) * (a + b)
  linarith only [hAb, hBb]

/-- The smooth-input extension used in SLN L2813–2816. The vanishing trace of the
difference with the reflected branch gives the interface cancellation via SmoothLocalEnergy. -/
public theorem SmoothH1Extend.of_inputs (hcollar : SignedCollarCoordinates.Stmt) :
    SmoothH1Extend.Stmt := by
  intro d Ω hd
  let D := Ω.interior
  let n := Ω.normal
  have hclass : InDomainClass Ω D n := reference_member Ω
  obtain ⟨hD, _, _, _, hnormal, _⟩ := DomainClassBasic.proof Ω D n hd hclass
  obtain ⟨ρ, C, hρ, hC, hc⟩ := hcollar Ω hd
  obtain ⟨t, π, hS, ht, hπ, hray, hcoord, hmaps, hinv, hj⟩ := hc D n hclass
  let S := signedCollar D ρ
  let T := S \ closure D
  let R := fun x => (2 : ℝ) • π x - x
  have hT : MeasurableSet T := hS.measurableSet.diff isClosed_closure.measurableSet
  have hRs : ContDiffOn ℝ ∞ R S := by
    have h2 : ContDiffOn ℝ ∞ (fun x => (2 : ℝ) • π x) S := hπ.const_smul _
    exact h2.sub contDiffOn_id
  have hSK : Metric.cthickening (ρ / 2) (frontier D) ⊆ S :=
    Metric.cthickening_subset_thickening' (by positivity) (half_lt_self hρ) _
  have hK : IsCompact (closure D) := Ω.bounded.isCompact_closure
  have hfrontK : IsCompact (frontier D) := hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfront : volume (frontier D) = 0 := Ω.convex.addHaar_frontier volume
  have hrabs (x : Point d) (hx : x ∈ S) : |t x| < ρ := (hcoord x hx).2.1
  have hgeom (x : Point d) (hx : x ∈ S) :
      R x = collarPoint n (π x) (-t x) := by
    have hx' := (hcoord x hx).2.2.1
    calc
      R x = (2 : ℝ) • π x - collarPoint n (π x) (t x) :=
        congrArg (fun z => (2 : ℝ) • π x - z) hx'
      _ = _ := by simp only [collarPoint, two_smul, neg_smul]; abel
  have hface (y : Point d) (hy : y ∈ frontier D) : y ∈ S ∧ t y = 0 ∧ R y = y := by
    have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
    obtain ⟨hyS, hπy, hty⟩ := hray y hy 0 h0
    simp only [collarPoint, zero_smul, sub_zero] at hyS hπy hty
    exact ⟨hyS, hty, by simp [R, hπy, two_smul]⟩
  have hdist (x : Point d) (hx : x ∈ S) :
      Metric.infEDist x (frontier D) ≤ ENNReal.ofReal |t x| := by
    have hy := (hcoord x hx).1
    refine (Metric.infEDist_le_edist_of_mem hy).trans_eq ?_
    rw [edist_dist]
    congr 1
    calc
      dist x (π x) = dist (collarPoint n (π x) (t x)) (π x) :=
        congrArg (fun z => dist z (π x)) (hcoord x hx).2.2.1
      _ = |t x| := by
        rw [dist_comm, dist_eq_norm, collarPoint, sub_sub_cancel, norm_smul,
          Real.norm_eq_abs, (hnormal (π x) hy).1, mul_one]
  have hinto : MapsTo R T D := by
    intro x hx
    have hxs : x ∈ S := hx.1
    have hxneg : t x < 0 := by
      have hxle := le_of_not_gt (fun h => hx.2 (subset_closure ((hcoord x hxs).2.2.2.1.2 h)))
      refine lt_of_le_of_ne hxle ?_
      intro hzero
      have hxp : x = π x := by simpa [hzero, collarPoint] using (hcoord x hxs).2.2.1
      exact hx.2 (hxp ▸ frontier_subset_closure (hcoord x hxs).1)
    have hrmem : -t x ∈ Ioo (-ρ) ρ := by
      have hh := abs_lt.mp (hrabs x hxs)
      constructor <;> linarith [hh.1, hh.2]
    have htR : t (R x) = -t x := by
      rw [hgeom x hxs]
      exact (hray (π x) (hcoord x hxs).1 (-t x) hrmem).2.2
    exact ((hcoord (R x) (hmaps hxs)).2.2.2.1).2 (by rw [htR]; linarith)
  have hinj : InjOn R T :=
    fun x hx y hy he => (hinv x hx.1).symm.trans ((congrArg R he).trans (hinv y hy.1))
  have hpush := mirror_push_le hS hT (D := D) (fun _ hx => hx.1) hRs hinj hinto hC
    (fun x hx => (hj x hx.1).2.1)
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  obtain ⟨M, hM, hχ'⟩ := cutoff_deriv_bound χ
  let P := ((d : ℝ) + 1) * (C * (d : ℝ) + M)
  let K := C * (1 + 2 * P ^ 2)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨2 * Real.sqrt (1 + K), by positivity, ?_⟩
  intro m v hv
  obtain ⟨g, hg, hgv⟩ := smoothly_localize hK hv
  obtain ⟨H, hH, hHcs, hHsupp, hHface, hHbd⟩ := cutoff_reflected_branch hS hSK hfrontK
    ht hRs hdist hface (fun x hx => (hcoord x hx).2.2.2.2.2.1) (fun x hx => (hj x hx).1)
    χ rfl hχ' hg
  have hface' : EqOn g H (frontier D) := fun x hx => (hHface hx).symm
  have hgrad (x : Point d) (hx : x ∈ T) :
      ‖gradVec H x‖ ≤ P * (‖g (R x)‖ + ‖gradVec g (R x)‖) := by
    have ha := pack_norm_le (fderiv ℝ H x)
    have hb := op_norm_le_pack (fderiv ℝ g (R x))
    calc
      _ ≤ ((d : ℝ) + 1) * ‖fderiv ℝ H x‖ := ha
      _ ≤ ((d : ℝ) + 1) * (C * ‖fderiv ℝ g (R x)‖ + M * ‖g (R x)‖) := by
        gcongr
        exact (hHbd x hx.1).2
      _ ≤ ((d : ℝ) + 1) * (C * ((d : ℝ) * ‖gradVec g (R x)‖) + M * ‖g (R x)‖) := by
        gcongr
        exact hb
      _ ≤ _ := by
        dsimp [P]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg d)) (norm_nonneg (g (R x))),
          mul_nonneg hM (norm_nonneg (gradVec g (R x)))]
  have hg2 : MemLp g 2 (bulk Ω) :=
    memLp_compact_restrict hD.measurableSet hK subset_closure hg.continuous.continuousOn
  have hgD2 : MemLp (gradVec g) 2 (bulk Ω) :=
    memLp_compact_restrict hD.measurableSet hK subset_closure (gradient_continuous hg).continuousOn
  have hH2 := hH.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hHcs
  have hHDcs := hHcs.of_isClosed_subset (isClosed_tsupport (gradVec H)) gradient_support
  have hHD2 := (gradient_continuous hH).memLp_of_hasCompactSupport (μ := volume) (p := 2) hHDcs
  have hV2 := hg2.piecewise hD.measurableSet (hH2.mono_measure Measure.restrict_le_self)
  have hW2 := hgD2.piecewise hD.measurableSet (hHD2.mono_measure Measure.restrict_le_self)
  have hsq := reflected_square_estimate hT hC.le hpush hg2 hgD2 hH2 hHD2
    (fun x hx => (hHbd x hx.1).1) hgrad
  have hbound := mirror_norm_sum hD hS.measurableSet hfront hg2 hgD2 hH2 hHD2 hHsupp hK0 hsq
  have heq : g =ᵐ[bulk Ω] v :=
    (ae_restrict_mem hD.measurableSet).mono fun x hx => hgv (subset_closure hx)
  have heqD : gradVec g =ᵐ[bulk Ω] gradVec v := by
    filter_upwards [ae_restrict_mem (μ := volume) hD.measurableSet] with x hx
    have he : g =ᶠ[𝓝 x] v := (show ∀ᶠ y in 𝓝 x, y ∈ D from hD.mem_nhds hx).mono
      fun y hy => hgv (subset_closure hy)
    exact congrArg (packGradient (d := d) (m := m)) he.fderiv_eq
  refine ⟨(memLp_congr_ae heq).mp hg2, (memLp_congr_ae heqD).mp hgD2, D.piecewise g H,
    D.piecewise (gradVec g) (gradVec H), glued_weak_gradient hd hclass hg hH hface' hV2 hW2,
    ?_, ?_, ?_⟩
  · intro x hx
    exact (piecewise_eq_of_mem D g H hx).trans (hgv (subset_closure hx))
  · filter_upwards [ae_restrict_mem (μ := volume) hD.measurableSet, heqD] with x hx hxe
    exact (piecewise_eq_of_mem D _ _ hx).trans hxe
  · have hgNorm : normLp 2 (bulk Ω) g = normLp 2 (bulk Ω) v :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae heq)
    have hgDNorm : normLp 2 (bulk Ω) (gradVec g) = normLp 2 (bulk Ω) (gradVec v) :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae heqD)
    change _ ≤ _ * (normLp 2 (bulk Ω) g + normLp 2 (bulk Ω) (gradVec g)) at hbound
    rwa [hgNorm, hgDNorm] at hbound

end Reflection

end BoundaryLayers
