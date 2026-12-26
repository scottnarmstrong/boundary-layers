/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Trace
public import BoundaryLayers.Statements.Found.Class
public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The multiplicative estimate underlying KLS L2220–2223, by integration
on inward rays as in PROOF §1.1. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Integrate the derivative of the squared norm times the linear cutoff. -/
private theorem ray_bound {v : Point d → F} {U : Set (Point d)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    {y n : Point d} (hn : ‖n‖ = 1) {h : ℝ} (hh : 0 < h)
    (hpath : MapsTo (fun t : ℝ => y - t • n) (Icc 0 h) U) :
    ‖v y‖ ^ 2 ≤ ∫ t in Ioo 0 h,
      h⁻¹ * ‖v (y - t • n)‖ ^ 2 + 2 * ‖v (y - t • n)‖ * ‖fderiv ℝ v (y - t • n)‖ := by
  let x : ℝ → Point d := fun t => y - t • n
  let η : ℝ → ℝ := fun t => 1 - h⁻¹ * t
  let g : ℝ → ℝ := fun t => ‖v (x t)‖ ^ 2
  let w : ℝ → ℝ := fun t => 2 * inner ℝ (v (x t)) (fderiv ℝ v (x t) (-n))
  let k : ℝ → ℝ := fun t => h⁻¹ * g t - η t * w t
  have hxc : Continuous x := continuous_const.sub (continuous_id.smul continuous_const)
  have hvcont := hv.continuousOn.comp hxc.continuousOn hpath
  have hdcont : ContinuousOn (fun t => fderiv ℝ v (x t)) (Icc 0 h) :=
    (hv.continuousOn_fderiv_of_isOpen hU (by simp)).comp hxc.continuousOn hpath
  have hg : ContinuousOn g (Icc 0 h) := hvcont.norm.pow 2
  have hw : ContinuousOn w (Icc 0 h) :=
    continuousOn_const.mul (hvcont.inner (hdcont.clm_apply continuousOn_const))
  have hη : Continuous η := continuous_const.sub (continuous_const.mul continuous_id)
  have hk : ContinuousOn k (Icc 0 h) :=
    (continuousOn_const.mul hg).sub (hη.continuousOn.mul hw)
  have hderiv : ∀ t ∈ Icc 0 h, HasDerivAt (fun s => -(η s * g s)) (k t) t := by
    intro t ht
    have hx' : HasDerivAt x (-n) t := by
      simpa [x, Pi.sub_def] using (hasDerivAt_const t y).sub ((hasDerivAt_id t).smul_const n)
    have hv' := ((hv.differentiableOn (by simp) _ (hpath ht)).differentiableAt
      (hU.mem_nhds (hpath ht))).hasFDerivAt
    have hg' : HasDerivAt g (w t) t := (hv'.comp_hasDerivAt t hx').norm_sq
    have hη' : HasDerivAt η (-h⁻¹) t := by
      simpa [η, Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul h⁻¹)
    convert (hη'.mul hg').neg using 1
    dsimp [k]
    ring
  have hftc : (∫ t in Ioo 0 h, k t) = g 0 := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa [uIcc_of_le hh.le] using hderiv)
      ((by simpa [uIcc_of_le hh.le] using hk : ContinuousOn k (uIcc 0 h)).intervalIntegrable)
    rw [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo] at heq
    simpa [η, inv_mul_cancel₀ hh.ne'] using heq
  have hupper : ContinuousOn (fun t => h⁻¹ * g t +
      2 * ‖v (x t)‖ * ‖fderiv ℝ v (x t)‖) (Icc 0 h) :=
    (continuousOn_const.mul hg).add
      ((continuousOn_const.mul hvcont.norm).mul hdcont.norm)
  rw [← show g 0 = ‖v y‖ ^ 2 by simp [g, x], ← hftc]
  apply setIntegral_mono_on (hk.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
    (hupper.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
  intro t ht
  have hη0 : 0 ≤ η t := by
    dsimp [η]
    exact sub_nonneg.mpr (by simpa [inv_mul_cancel₀ hh.ne'] using
      mul_le_mul_of_nonneg_left ht.2.le (inv_nonneg.mpr hh.le))
  have hη1 : η t ≤ 1 := sub_le_self _ (mul_nonneg (inv_nonneg.mpr hh.le) ht.1.le)
  have hnorm : ‖fderiv ℝ v (x t) (-n)‖ ≤ ‖fderiv ℝ v (x t)‖ := by
    simpa [hn] using (fderiv ℝ v (x t)).le_opNorm (-n)
  have hi := (abs_real_inner_le_norm (v (x t)) (fderiv ℝ v (x t) (-n))).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  change h⁻¹ * g t - η t * w t ≤ h⁻¹ * g t + 2 * ‖v (x t)‖ * ‖fderiv ℝ v (x t)‖
  rw [sub_eq_add_neg]
  apply add_le_add_right
  rw [show -(η t * w t) = η t * (2 * -inner ℝ (v (x t)) (fderiv ℝ v (x t) (-n))) by
    dsimp [w]; ring]
  have hj := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hi) (by norm_num : (0 : ℝ) ≤ 2)
  exact (mul_le_mul_of_nonneg_left hj hη0).trans
    (mul_le_of_le_one_left (by positivity) hη1) |>.trans_eq (by ring)

/-- A lower density bound controls the unweighted pushforward on a patch. -/
private theorem map_le_of_density {P Q : Measure (Point d × ℝ)}
    {Φ : Point d × ℝ → Point d} {J : Point d × ℝ → ℝ} {c : ℝ}
    {T S : Set (Point d)} (hT : MeasurableSet T) (hc : 0 < c)
    (hQP : Q ≤ P) (hΦ : AEMeasurable Φ P) (hJ : ∀ᵐ z ∂Q, c ≤ J z)
    (hmem : ∀ᵐ z ∂Q, Φ z ∈ T)
    (hmap : Measure.map Φ (P.withDensity (fun z => ENNReal.ofReal (J z))) =
      volume.restrict S) :
    Measure.map Φ Q ≤ ENNReal.ofReal c⁻¹ • volume.restrict T := by
  let W := fun z => ENNReal.ofReal (J z)
  have hW : ENNReal.ofReal c • Q ≤ P.withDensity W := by
    rw [← withDensity_const]
    refine (withDensity_mono (hJ.mono fun _ hz => ENNReal.ofReal_le_ofReal hz)).trans ?_
    apply Measure.le_iff.mpr
    intro s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    exact lintegral_mono' (Measure.restrict_mono Subset.rfl hQP) le_rfl
  have hΦQ := hΦ.mono_measure hQP
  have hΦW : AEMeasurable Φ (P.withDensity W) :=
    hΦ.mono_ac (withDensity_absolutelyContinuous P W)
  have hpush : ENNReal.ofReal c • Measure.map Φ Q ≤ volume.restrict S := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hΦQ hs, ← hmap,
      Measure.map_apply_of_aemeasurable hΦW hs]
    exact hW (Φ ⁻¹' s)
  have hsupp : ∀ᵐ x ∂Measure.map Φ Q, x ∈ T := (ae_map_iff hΦQ hT).2 hmem
  have hlocal := Measure.restrict_mono Subset.rfl hpush (s := T) (s' := T)
  rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem hsupp] at hlocal
  have hlocal' : ENNReal.ofReal c • Measure.map Φ Q ≤ volume.restrict T :=
    hlocal.trans (Measure.restrict_mono Subset.rfl Measure.restrict_le_self)
  calc
    Measure.map Φ Q = ENNReal.ofReal c⁻¹ • (ENNReal.ofReal c • Measure.map Φ Q) := by
      rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
        ENNReal.ofReal_one, one_smul]
    _ ≤ ENNReal.ofReal c⁻¹ • volume.restrict T := fun s => by
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
      exact hlocal' s

private theorem memLp_of_ae_compact {E : Type} [NormedAddCommGroup E]
    {f : Point d → E} {K : Set (Point d)} {μ : Measure (Point d)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hf : ContinuousOn f K) : MemLp f 2 μ := by
  have hm : AEStronglyMeasurable f μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact hf.aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound hm M (hμ.mono fun x hx => hM x hx)

private theorem normLp_two {E : Type} [NormedAddCommGroup E]
    {f : Point d → E} {μ : Measure (Point d)} (hf : MemLp f 2 μ) :
    normLp 2 μ f = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have htwo : exponent 2 = 2 := by norm_num [exponent]
  rw [normLp, htwo, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness)
    hf.aestronglyMeasurable]
  norm_num [Real.sqrt_eq_rpow]

private theorem normLp_two_sq {E : Type} [NormedAddCommGroup E]
    {f : Point d → E} {μ : Measure (Point d)} (hf : MemLp f 2 μ) :
    normLp 2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [normLp_two hf, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- Apply the ray estimate on a boundary patch whose inward segments stay in the bulk patch. -/
private theorem collar_trace {D B T U : Set (Point d)} {n : Point d → Point d}
    {σ : Measure (Point d)} [IsFiniteMeasure σ] {v : Point d → F}
    {ρ c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hhρ : h ≤ ρ) (hT : MeasurableSet T)
    (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (hB : MeasurableSet B) (hσ : σ ≤ domainSurface D)
    (hsupp : ∀ᵐ y ∂σ, y ∈ frontier D ∩ B)
    (hn : ∀ y ∈ frontier D, ‖n y‖ = 1)
    (hpath : ∀ y ∈ frontier D ∩ B, MapsTo (collarPoint n y) (Icc 0 h) U)
    (hreach : ∀ y ∈ frontier D ∩ B, MapsTo (collarPoint n y) (Ioo 0 h) T)
    {J : Point d × ℝ → ℝ}
    (hJ : ∀ z ∈ frontier D ×ˢ Ioo 0 ρ, c ≤ J z)
    (hmap : let P := (domainSurface D).prod (volume.restrict (Ioo 0 h))
            let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
            AEMeasurable Φ P ∧ Measure.map Φ (P.withDensity (fun z => ENNReal.ofReal (J z))) =
              volume.restrict (boundaryStrip D h))
    (hvb : MemLp v 2 (volume.restrict T))
    (hdb : MemLp (fun x => fderiv ℝ v x) 2 (volume.restrict T))
    (hvs : MemLp v 2 σ) :
    normLp 2 σ v ^ 2 ≤ c⁻¹ * (h⁻¹ * normLp 2 (volume.restrict T) v ^ 2 +
      2 * (normLp 2 (volume.restrict T) v * normLp 2 (volume.restrict T) (fun x => fderiv ℝ v x))) := by
  let τ := volume.restrict (Ioo (0 : ℝ) h)
  let Q := σ.prod τ
  let P := (domainSurface D).prod τ
  let Φ := fun z : Point d × ℝ => collarPoint n z.1 z.2
  have hQ : Q ≤ P := Measure.prod_mono hσ le_rfl
  have hΦ : AEMeasurable Φ Q := hmap.1.mono_measure hQ
  have hsupp' : ∀ᵐ z ∂Q, z ∈ (frontier D ∩ B) ×ˢ Ioo 0 h := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      ((isClosed_frontier.measurableSet.inter hB).prod measurableSet_Ioo)).2
    filter_upwards [hsupp] with y hy
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ⟨hy, ht⟩
  have hle : Measure.map Φ Q ≤ ENNReal.ofReal c⁻¹ • volume.restrict T :=
    map_le_of_density hT hc hQ hmap.1
      (hsupp'.mono fun z hz => hJ z ⟨hz.1.1, hz.2.1, hz.2.2.trans_le hhρ⟩)
      (hsupp'.mono fun z hz => hreach z.1 hz.1 hz.2) hmap.2
  let A := fun x => ‖v x‖ ^ 2
  let G := fun x => ‖v x‖ * ‖fderiv ℝ v x‖
  let L := fun x => h⁻¹ * A x + 2 * G x
  have hA : Integrable A (volume.restrict T) :=
    hvb.integrable_norm_pow (p := 2) (by decide)
  have hG : Integrable G (volume.restrict T) := hvb.norm.integrable_mul hdb.norm
  have hL : Integrable L (volume.restrict T) :=
    (hA.const_mul h⁻¹).add (hG.const_mul 2)
  have hLi := (hL.smul_measure (c := ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top).mono_measure hle
  have hLQ := hLi.comp_aemeasurable hΦ
  have hCS : (∫ x, G x ∂volume.restrict T) ≤
      normLp 2 (volume.restrict T) v * normLp 2 (volume.restrict T) (fun x => fderiv ℝ v x) := by
    rw [normLp_two hvb, normLp_two hdb]
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict T)
      (f := fun x => ‖v x‖) (g := fun x => ‖fderiv ℝ v x‖)
      Real.HolderConjugate.two_two (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ => norm_nonneg _) (by rw [htwo]; exact hvb.norm)
      (by rw [htwo]; exact hdb.norm)
    norm_num [Real.sqrt_eq_rpow] at h
    simpa only [G, Real.sqrt_eq_rpow] using h
  calc
    normLp 2 σ v ^ 2 = ∫ y, A y ∂σ := normLp_two_sq hvs
    _ ≤ ∫ y, (∫ t, L (Φ (y, t)) ∂τ) ∂σ := by
      apply integral_mono_ae (hvs.integrable_norm_pow (p := 2) (by decide))
        hLQ.integral_prod_left
      refine hsupp.mono fun y hy => ?_
      simpa only [L, A, G, Φ, τ, collarPoint, mul_assoc, Function.comp_def] using
        ray_bound hU hv (hn y hy.1) hh (hpath y hy)
    _ = ∫ z, L (Φ z) ∂Q := (integral_prod _ hLQ).symm
    _ = ∫ x, L x ∂Measure.map Φ Q := (integral_map hΦ hLi.aestronglyMeasurable).symm
    _ ≤ ∫ x, L x ∂ENNReal.ofReal c⁻¹ • volume.restrict T :=
      integral_mono_measure hle (ae_of_all _ fun _ => by dsimp [L, A, G]; positivity)
        (hL.smul_measure ENNReal.ofReal_ne_top)
    _ = c⁻¹ * (h⁻¹ * normLp 2 (volume.restrict T) v ^ 2 + 2 * (∫ x, G x ∂volume.restrict T)) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), normLp_two_sq hvb]
      change c⁻¹ * (∫ x, L x ∂volume.restrict T) = _
      rw [show L = (fun x => h⁻¹ * A x + 2 * G x) from rfl,
        integral_add (hA.const_mul h⁻¹) (hG.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by gcongr

/-- A positive point of a ray below the common width is in the domain. -/
private theorem ray_mem_domain {D : Set (Point d)} {n : Point d → Point d} {ρ : ℝ}
    (himage : (fun z : Point d × ℝ => collarPoint n z.1 z.2) ''
      (frontier D ×ˢ Ioo 0 ρ) = boundaryStrip D ρ)
    {y : Point d} (hy : y ∈ frontier D) {t : ℝ} (ht : t ∈ Ioo 0 ρ) :
    collarPoint n y t ∈ D := by
  have hm : collarPoint n y t ∈ boundaryStrip D ρ := by
    rw [← himage]
    exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
  exact hm.1

/-- The fixed domain of AKMP L173–176 and the trace estimate of KLS L2220–2223. -/
public theorem DomainTrace.of_inputs (hcollar : DomainCollar.Stmt)
    (hball : DomainSurfaceBall.Stmt) : DomainTrace.Stmt := by
  intro d Ω hd
  have hclass : InDomainClass Ω Ω.interior Ω.normal := by
    have heq : dilatedDomain Ω 1 0 = Ω.interior := by simp [dilatedDomain]
    exact Or.inl ⟨1, le_rfl, 0, heq.symm, by simp [EqOn]⟩
  obtain ⟨ρ, c, C, hρ, _, hc, _, hcollar⟩ := hcollar Ω hd
  obtain ⟨J, _, hJ, _, himage, _, hmap⟩ := hcollar Ω.interior Ω.normal hclass
  obtain ⟨M, _, hball⟩ := hball Ω hd
  let h := ρ / 4
  have hh : 0 < h := by dsimp [h]; positivity
  have hhρ : h < ρ := by dsimp [h]; linarith
  have hK : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  let σ := domainSurface Ω.interior
  have hfront : ∀ᵐ y ∂σ, y ∈ frontier Ω.interior := ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Point d)).mp hK.isBounded
  let : IsFiniteMeasure σ := by
    have ha : ∀ᵐ y ∂σ, y ∈ Metric.ball 0 (max R 1) :=
      hfront.mono fun y hy => Metric.ball_subset_ball (le_max_left _ _)
        (hR (frontier_subset_closure hy))
    refine ⟨?_⟩
    rw [← Measure.restrict_eq_self_of_ae_mem ha, Measure.restrict_apply_univ]
    exact (hball Ω.interior Ω.normal hclass 0 (max R 1) (lt_of_lt_of_le zero_lt_one
      (le_max_right _ _))).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨φ, hφ, hD, hnormal⟩ := Ω.definingFunction
  have hopen : IsOpen Ω.interior := by rw [hD]; exact isOpen_lt hφ.continuous continuous_const
  have hunit : ∀ y ∈ frontier Ω.interior, ‖Ω.normal y‖ = 1 := fun y hy => (hnormal y hy).2.1
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := Ω.interior))).trans_lt hK.measure_lt_top).ne
  refine ⟨c⁻¹ * (h⁻¹ + 2), by positivity, ?_⟩
  intro F _ _ _ v hv
  obtain ⟨U, hU, hKU, hv⟩ := hv
  have hbulk : ∀ᵐ x ∂bulk Ω, x ∈ closure Ω.interior :=
    (ae_restrict_mem hopen.measurableSet).mono fun _ hx => subset_closure hx
  have hsurf : ∀ᵐ x ∂σ, x ∈ closure Ω.interior :=
    hfront.mono fun _ hx => frontier_subset_closure hx
  have hvb := memLp_of_ae_compact hK hbulk (hv.continuousOn.mono hKU)
  have hdb := memLp_of_ae_compact hK hbulk
    ((hv.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  have hvs := memLp_of_ae_compact hK hsurf (hv.continuousOn.mono hKU)
  refine ⟨hvb, hdb, hvs, ?_⟩
  have hreach : ∀ y ∈ frontier Ω.interior ∩ univ,
      MapsTo (collarPoint Ω.normal y) (Ioo 0 h) Ω.interior :=
    fun y hy t ht => ray_mem_domain himage hy.1 ⟨ht.1, ht.2.trans hhρ⟩
  have hpath : ∀ y ∈ frontier Ω.interior ∩ univ,
      MapsTo (collarPoint Ω.normal y) (Icc 0 h) U := by
    intro y hy t ht
    apply hKU
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa [collarPoint] using frontier_subset_closure hy.1
    · exact subset_closure (ray_mem_domain himage hy.1 ⟨ht0, ht.2.trans_lt hhρ⟩)
  have ht := collar_trace hc hh hhρ.le hopen.measurableSet hU hv MeasurableSet.univ
    (le_refl σ) (hfront.mono fun _ hy => ⟨hy, mem_univ _⟩) hunit hpath hreach
    (fun z hz => (hJ z hz).1) (hmap h hh hhρ.le) hvb hdb hvs
  refine ht.trans ?_
  have ha : 0 ≤ normLp 2 (bulk Ω) v := lpNorm_nonneg
  have hb : 0 ≤ normLp 2 (bulk Ω) (fun x => fderiv ℝ v x) := lpNorm_nonneg
  have hi : 0 ≤ h⁻¹ := inv_nonneg.mpr hh.le
  rw [mul_assoc c⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
  simp only [bulk] at ha hb ⊢
  nlinarith [mul_nonneg hi (mul_nonneg ha hb), sq_nonneg (normLp 2 (bulk Ω) v)]

/-- Localize KLS L2220–2223 to the true face using rays of depth proportional to the radius.
The class includes the half-spaces of SZ16 L773–778. -/
public theorem CapTrace.of_inputs (hcollar : DomainCollar.Stmt)
    (hball : DomainSurfaceBall.Stmt) (hbasic : DomainClassBasic.Stmt) : CapTrace.Stmt := by
  intro d Ω hd
  obtain ⟨ρ, c, C, hρ, hρ1, hc, _, hcollar⟩ := hcollar Ω hd
  obtain ⟨M, _, hball⟩ := hball Ω hd
  let κ := ρ / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by dsimp [κ]; linarith
  refine ⟨c⁻¹ * (κ⁻¹ + 2), by positivity, ?_⟩
  intro D n hD p _ r hr hr1 F _ _ _ v hv
  obtain ⟨hopen, _, _, _, hnormal, _⟩ := hbasic Ω D n hd hD
  obtain ⟨J, _, hJ, _, himage, _, hmap⟩ := hcollar D n hD
  obtain ⟨U, hU, hKU, hv⟩ := hv
  let h := κ * r
  have hh : 0 < h := mul_pos hκ hr
  have hhρ : h < ρ :=
    (mul_le_of_le_one_right hκ.le hr1).trans_lt (by dsimp [κ]; linarith)
  have hhr : h ≤ r / 4 := by
    simpa [div_eq_mul_inv, h, mul_comm] using mul_le_mul_of_nonneg_right hκ1 hr.le
  let T := D ∩ Metric.ball p r
  let B := Metric.ball p (r / 2)
  let μ := volume.restrict T
  let σ := (domainSurface D).restrict B
  have hT : MeasurableSet T := hopen.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hK : IsCompact (closure T) :=
    (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := T))).trans_lt hK.measure_lt_top).ne
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    ((hball D n hD p (r / 2) (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
  have hσ : σ ≤ domainSurface D := Measure.restrict_le_self
  have hsurf : ∀ᵐ y ∂σ, y ∈ frontier D ∩ B := by
    filter_upwards [ae_mono hσ (ae_restrict_mem isClosed_frontier.measurableSet),
      ae_restrict_mem hB] with y hy hby using ⟨hy, hby⟩
  have hface : frontier D ∩ B ⊆ closure T := by
    intro y hy
    exact Metric.isOpen_ball.closure_inter
      ⟨frontier_subset_closure hy.1, Metric.ball_subset_ball (by linarith) hy.2⟩
  have hbulk : ∀ᵐ x ∂μ, x ∈ closure T :=
    (ae_restrict_mem hT).mono fun _ hx => subset_closure hx
  have hvb := memLp_of_ae_compact hK hbulk (hv.continuousOn.mono hKU)
  have hdb := memLp_of_ae_compact hK hbulk
    ((hv.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  have hvs := memLp_of_ae_compact hK (hsurf.mono fun _ hy => hface hy)
    (hv.continuousOn.mono hKU)
  refine ⟨hvb, hdb, hvs, ?_⟩
  have hstay : ∀ y ∈ frontier D ∩ B, MapsTo (collarPoint n y) (Icc 0 h) (Metric.ball p r) := by
    intro y hy t ht
    have hdty : dist (collarPoint n y t) y = t := by
      rw [dist_comm, dist_eq_norm, collarPoint, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1, (hnormal y hy.1).1, mul_one]
    have hdy : dist y p < r / 2 := hy.2
    exact Metric.mem_ball.mpr ((dist_triangle _ y p).trans_lt
      (by rw [hdty]; linarith [ht.2]))
  have hreach : ∀ y ∈ frontier D ∩ B, MapsTo (collarPoint n y) (Ioo 0 h) T :=
    fun y hy t ht => ⟨ray_mem_domain himage hy.1 ⟨ht.1, ht.2.trans hhρ⟩,
      hstay y hy (Ioo_subset_Icc_self ht)⟩
  have hpath : ∀ y ∈ frontier D ∩ B, MapsTo (collarPoint n y) (Icc 0 h) U := by
    intro y hy t ht
    apply hKU
    rcases ht.1.eq_or_lt with rfl | ht0
    · simpa [collarPoint] using hface hy
    · exact subset_closure
        ⟨ray_mem_domain himage hy.1 ⟨ht0, ht.2.trans_lt hhρ⟩, hstay y hy ht⟩
  have ht := collar_trace hc hh hhρ.le hT hU hv hB hσ hsurf
    (fun y hy => (hnormal y hy).1) hpath hreach
    (fun z hz => (hJ z hz).1) (hmap h hh hhρ.le) hvb hdb hvs
  refine ht.trans ?_
  change c⁻¹ * (h⁻¹ * normLp 2 μ v ^ 2 +
    2 * (normLp 2 μ v * normLp 2 μ (fun x => fderiv ℝ v x))) ≤
    c⁻¹ * (κ⁻¹ + 2) *
      (normLp 2 μ v * normLp 2 μ (fun x => fderiv ℝ v x) + r⁻¹ * normLp 2 μ v ^ 2)
  rw [mul_assoc c⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
  have hprod : 0 ≤ normLp 2 μ v * normLp 2 μ (fun x => fderiv ℝ v x) :=
    mul_nonneg lpNorm_nonneg lpNorm_nonneg
  have hsq : 0 ≤ r⁻¹ * normLp 2 μ v ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg _)
  rw [show h⁻¹ = κ⁻¹ * r⁻¹ by change (κ * r)⁻¹ = _; field_simp [hκ.ne', hr.ne']]
  nlinarith [mul_nonneg (inv_nonneg.mpr hκ.le) hprod, hsq]

end BoundaryLayers
