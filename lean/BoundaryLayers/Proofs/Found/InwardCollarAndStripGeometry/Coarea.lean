/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.Collar
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Inward strip change of variables. The surface normalization is that of AKMP L365–373;
the inward strip is the one in SLN L2214–2220. -/

open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

private abbrev CollarParameters (k : ℕ) := WithLp 2 (Point k × ℝ)

private theorem exists_normal_frame {k d : ℕ} (ν : Point d)
    (E : Point k →ₗᵢ[ℝ] Point d) (hν : ‖ν‖ = 1)
    (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0}) :
    ∃ e : CollarParameters k ≃ₗᵢ[ℝ] Point d, ∀ q, e q = E q.fst - q.snd • ν := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (Point k) ℝ
  let L : CollarParameters k →L[ℝ] Point d :=
    (E.toContinuousLinearMap.comp (fst ℝ (Point k) ℝ) -
      (snd ℝ (Point k) ℝ).smulRight ν).comp (P : _ →L[ℝ] _)
  have hL (q : CollarParameters k) : L q = E q.fst - q.snd • ν := rfl
  have hn (q : CollarParameters k) : ‖L q‖ = ‖q‖ := by
    have ho : inner ℝ (E q.fst) ν = 0 := by
      have hmem : E q.fst ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨q.fst, rfl⟩
      rwa [hE] at hmem
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hL, norm_sub_sq_real,
      real_inner_smul_right, ho, mul_zero, mul_zero, sub_zero, norm_smul, hν, mul_one,
      Real.norm_eq_abs, sq_abs, E.norm_map, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  let I : CollarParameters k →ₗᵢ[ℝ] Point d := ⟨L.toLinearMap, hn⟩
  have hsurj : Function.Surjective I := by
    intro x
    let t := inner ℝ x ν
    have hx : x - t • ν ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := by
      rw [hE]
      change inner ℝ (x - t • ν) ν = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      exact sub_self _
    obtain ⟨z, hz⟩ := hx
    refine ⟨WithLp.toLp 2 (z, -t), ?_⟩
    change L (WithLp.toLp 2 (z, -t)) = x
    rw [hL]
    change E z - (-t) • ν = x
    rw [show E z = x - t • ν from hz, neg_smul]
    abel
  exact ⟨LinearIsometryEquiv.ofSurjective I hsurj, hL⟩

private theorem map_mul_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {f : A → B} (hf : Measurable f) {u : A → ℝ≥0∞}
    (hu : Measurable u) {v : B → ℝ≥0∞} (hv : Measurable v) :
    (Measure.map f (μ.withDensity u)).withDensity v =
      Measure.map f (μ.withDensity (fun x => u x * v (f x))) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hgf : Measurable (fun a => g (f a)) := hg.comp hf
  have huv : Measurable (fun a => u a * v (f a)) := hu.mul (hv.comp hf)
  have hvgf : Measurable (fun a => (v * g) (f a)) := (hv.mul hg).comp hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hv hg,
    lintegral_map (hv.mul hg) hf, lintegral_map hg hf,
    lintegral_withDensity_eq_lintegral_mul _ hu hvgf,
    lintegral_withDensity_eq_lintegral_mul _ huv hgf]
  exact lintegral_congr fun x => (mul_assoc _ _ _).symm


private theorem chart_volume_map {k d : ℕ} {D : Set (Point d)}
    {Φ : Point d × ℝ → Point d} (hΦ : Measurable Φ)
    {γ : Point k → Point d} (hγ : Measurable γ)
    {X : Set (Point k)} (hX : MeasurableSet X)
    {A : Set (Point d)} {I : Set ℝ} (hI : MeasurableSet I)
    {w : Point k → ℝ≥0∞} (hw : Measurable w)
    (harea : Measure.map γ ((volume.restrict X).withDensity w) = (domainSurface D).restrict A)
    (e : CollarParameters k ≃ₗᵢ[ℝ] Point d) (p : Point d)
    {J : Point d × ℝ → ℝ} (hJ : Measurable J)
    (hγX : γ '' X = A)
    (hinj : InjOn Φ (A ×ˢ I)) (hiγ : InjOn γ X)
    (hs :
      let K := fun q : CollarParameters k => (γ q.fst, q.snd)
      let G := fun q => e.symm (Φ (K q) - p)
      let T := (WithLp.ofLp (p := 2)) ⁻¹' (X ×ˢ I)
      ∀ q ∈ T, DifferentiableAt ℝ G q ∧
        w q.fst * ENNReal.ofReal (J (K q)) = ENNReal.ofReal |(fderiv ℝ G q).det|) :
    Measure.map Φ (((domainSurface D).restrict A).prod (volume.restrict I) |>.withDensity
      (fun yt => ENNReal.ofReal (J yt))) = volume.restrict (Φ '' (A ×ˢ I)) := by
  let K := fun q : CollarParameters k => (γ q.fst, q.snd)
  let G := fun q => e.symm (Φ (K q) - p)
  let ep := (MeasurableEquiv.toLp 2 (Point k × ℝ)).symm
  let T := ep ⁻¹' (X ×ˢ I)
  let M : Measure (CollarParameters k) := volume.restrict T
  have hT : MeasurableSet T := (hX.prod hI).preimage ep.measurable
  have hep : MeasurePreserving ep volume (volume.prod volume) :=
    WithLp.volume_preserving_ofLp _ _
  have hmapM : Measure.map ep M = (volume.restrict X).prod (volume.restrict I) := by
    rw [Measure.prod_restrict, ← hep.map_eq, ep.restrict_map]
  have hKm : Measurable K := (hγ.comp ep.measurable.fst).prodMk ep.measurable.snd
  let out : CollarParameters k ≃ᵐ Point d := e.toMeasurableEquiv.trans
    (MeasurableEquiv.addRight p)
  have hout : MeasurePreserving out := e.measurePreserving.trans (measurePreserving_add_right volume p)
  have hGm : Measurable G :=
    e.symm.continuous.measurable.comp ((hΦ.comp hKm).sub measurable_const)
  have hcomp : out ∘ G = Φ ∘ K := by
    funext q
    change e (e.symm (Φ (K q) - p)) + p = Φ (K q)
    rw [e.apply_symm_apply, sub_add_cancel]
  have hKT : K '' T = A ×ˢ I := by
    rw [← hγX]
    ext yt
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q.fst, hq.1, rfl⟩, hq.2⟩
    · rintro ⟨⟨z, hz, he⟩, ht⟩
      exact ⟨WithLp.toLp 2 (z, yt.2), ⟨hz, ht⟩, Prod.ext he rfl⟩
  have hGT : out '' (G '' T) = Φ '' (A ×ˢ I) := by
    rw [image_image]
    change (out ∘ G) '' T = _
    rw [hcomp, show Φ ∘ K = fun q => Φ (K q) by rfl, ← image_image, hKT]
  have hinjG : InjOn G T := by
    intro q hq q' hq' he
    have hout' (u) : out (G u) = Φ (K u) := congrFun hcomp u
    have hh := congrArg out he
    rw [hout', hout'] at hh
    have hk := hinj (hKT ▸ mem_image_of_mem K hq) (hKT ▸ mem_image_of_mem K hq') hh
    have hz : γ q.fst = γ q'.fst := congrArg Prod.fst hk
    have ht : q.snd = q'.snd := congrArg (fun z : Point d × ℝ => z.2) hk
    exact ep.injective (Prod.ext (hiγ hq.1 hq'.1 hz) ht)
  have hprod :
      ((domainSurface D).restrict A).prod (volume.restrict I) =
        Measure.map K (M.withDensity (fun q => w q.fst)) := by
    rw [← harea, show (volume.restrict I) = Measure.map id (volume.restrict I) by simp,
      Measure.map_prod_map _ _ hγ measurable_id, prod_withDensity_left hw, ← hmapM]
    have hdens : (Measure.map ep M).withDensity (fun z => w z.1) =
        Measure.map ep (M.withDensity (fun q => w q.fst)) := by
      have hh := map_mul_density (μ := M) ep.measurable
        (u := (1 : CollarParameters k → ℝ≥0∞)) measurable_const
        (show Measurable (fun z : Point k × ℝ => w z.1) from hw.comp measurable_fst)
      change (Measure.map ep (M.withDensity 1)).withDensity (fun z => w z.1) =
        Measure.map ep (M.withDensity (fun q => 1 * w q.fst)) at hh
      simpa only [withDensity_one, one_mul] using hh
    rw [hdens, Measure.map_map (hγ.prodMap measurable_id) ep.measurable]
    rfl
  have hdet : (M.withDensity (fun q => w q.fst * ENNReal.ofReal (J (K q)))) =
      M.withDensity (fun q => ENNReal.ofReal |(fderiv ℝ G q).det|) :=
    withDensity_congr_ae (ae_restrict_of_forall_mem hT fun q hq => (hs q hq).2)
  have hWm : Measurable (fun q : CollarParameters k => w q.fst) := hw.comp ep.measurable.fst
  rw [hprod, map_mul_density hKm hWm hJ.ennreal_ofReal, hdet,
    Measure.map_map hΦ hKm, ← hcomp, ← Measure.map_map out.measurable hGm,
    map_withDensity_abs_det_fderiv_eq_addHaar volume hT.nullMeasurableSet
      (fun q hq => (hs q hq).1.hasFDerivAt.hasFDerivWithinAt) hinjG]
  change Measure.map out (volume.restrict (G '' T)) = _
  rw [← out.injective.preimage_image (s := G '' T), ← out.restrict_map, hout.map_eq, hGT]


private theorem graph_area_restrict (harea : GraphSurfaceArea.Stmt) {d : ℕ} (hd : 2 ≤ d)
    {D : Set (Point d)} {p ν : Point d} {ρ : ℝ} (hρ : 0 < ρ)
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph D p ν ρ E h) {A : Set (Point d)} (hA : MeasurableSet A)
    (hsub : A ⊆ (fun z => p + E z - h z • ν) '' ball 0 ρ) :
    let γ := fun z => p + E z - h z • ν
    let w := fun z => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
    Measure.map γ ((volume.restrict (γ ⁻¹' A ∩ ball 0 ρ)).withDensity w) =
      (domainSurface D).restrict A := by
  intro γ w
  have hs : Continuous γ :=
    (continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)
  have he := harea D p ν ρ E h hd hρ hg
  change Measure.map γ ((volume.restrict (ball 0 ρ)).withDensity w) =
    (domainSurface D).restrict (γ '' ball 0 ρ) at he
  have hre := congrArg (fun μ : Measure (Point d) => μ.restrict A) he
  change (Measure.map γ ((volume.restrict (ball 0 ρ)).withDensity w)).restrict A =
    ((domainSurface D).restrict (γ '' ball 0 ρ)).restrict A at hre
  rwa [Measure.restrict_map hs.measurable hA, restrict_withDensity (hs.measurable hA),
    Measure.restrict_restrict (hs.measurable hA), Measure.restrict_restrict hA,
    inter_eq_left.mpr hsub] at hre

private theorem graph_frame_at_frontier {d : ℕ} {D : Set (Point d)} {p ν : Point d} {ρ : ℝ}
    (hD : IsOpen D) {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph D p ν ρ E h)
    (e : CollarParameters (d - 1) ≃ₗᵢ[ℝ] Point d)
    (he : ∀ q, e q = E q.fst - q.snd • ν)
    {x : Point d} (hx : x ∈ frontier D)
    (hz : (e.symm (x - p)).fst ∈ ball 0 ρ) (ht : (e.symm (x - p)).snd ∈ Ioo (-ρ) ρ) :
    x = p + E (e.symm (x - p)).fst - h (e.symm (x - p)).fst • ν := by
  let coord := fun y : Point d => e.symm (y - p)
  have hc : Continuous coord := e.symm.continuous.comp (continuous_id.sub continuous_const)
  have hfst : Continuous (fun y => (coord y).fst) := (WithLp.fstL 2 ℝ _ _).continuous.comp hc
  have hsnd : Continuous (fun y => (coord y).snd) := (WithLp.sndL 2 ℝ _ _).continuous.comp hc
  have hy (y : Point d) : p + E (coord y).fst - (coord y).snd • ν = y := by
    rw [add_sub_assoc, ← he, show e (coord y) = y - p from e.apply_symm_apply _]
    abel
  have hmem (y : Point d) (hyz : (coord y).fst ∈ ball 0 ρ)
      (hyt : (coord y).snd ∈ Ioo (-ρ) ρ) :
      y ∈ D ↔ h (coord y).fst < (coord y).snd := by
    simpa only [hy] using hg.2.2.2.2.2.2 _ hyz _ hyt
  have heq : (coord x).snd = h (coord x).fst := by
    refine le_antisymm (le_of_not_gt fun H => hx.2 (by rw [hD.interior_eq]; exact (hmem x hz ht).mpr H)) ?_
    by_contra! H
    let V := (fun y => (coord y).fst) ⁻¹' ball 0 ρ ∩
      (fun y => (coord y).snd) ⁻¹' Ioo (-ρ) ρ ∩ {y | (coord y).snd < h (coord y).fst}
    have hV : IsOpen V := ((isOpen_ball.preimage hfst).inter (isOpen_Ioo.preimage hsnd)).inter
      (isOpen_lt hsnd (hg.2.2.1.continuous.comp hfst))
    have hxV : x ∈ V := ⟨⟨hz, ht⟩, H⟩
    obtain ⟨y, hyV, hyD⟩ := mem_closure_iff.mp hx.1 V hV hxV
    exact (lt_asymm hyV.2) ((hmem y hyV.1.1 hyV.1.2).mp hyD)
  exact (hy x).symm.trans (by rw [heq])


private theorem chart_collar_density (harea : GraphSurfaceArea.Stmt) {d : ℕ} (hd : 2 ≤ d)
    {D : Set (Point d)} (hD : IsOpen D) {p : Point d} {n : Point d → Point d}
    (hnm : Measurable n) {U : Set (Point d)} (hU : IsOpen U) (hp : p ∈ U)
    (hns : ContDiffOn ℝ ∞ n U)
    {ρ : ℝ} (hρ : 0 < ρ) {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph D p (n p) ρ E h) :
    let Φ := fun yt : Point d × ℝ => collarPoint n yt.1 yt.2
    ∃ b > 0, ∃ r > 0, ∃ J : Point d × ℝ → ℝ, Measurable J ∧
      (∀ yt ∈ ball p b ×ˢ Ioo (-r) r, 1 / 2 ≤ J yt ∧ J yt ≤ 2) ∧
      ∀ (A : Set (Point d)), MeasurableSet A → A ⊆ frontier D ∩ ball p b →
        ∀ a : ℝ, 0 < a → a ≤ r → InjOn Φ (A ×ˢ Ioo 0 a) →
          Measure.map Φ ((((domainSurface D).restrict A).prod (volume.restrict (Ioo 0 a))).withDensity
            (fun yt => ENNReal.ofReal (J yt))) = volume.restrict (Φ '' (A ×ˢ Ioo 0 a)) := by
  classical
  intro Φ
  obtain ⟨e, he⟩ := exists_normal_frame (n p) E hg.1 hg.2.1
  let Z := CollarParameters (d - 1)
  let φ : Z →L[ℝ] Point (d - 1) := WithLp.fstL 2 ℝ _ _
  let τ : Z →L[ℝ] ℝ := WithLp.sndL 2 ℝ _ _
  let c := fun y => φ (e.symm (y - p))
  let γ := fun z => p + E z - h z • n p
  have hγ0 : γ 0 = p := by simp [γ, hg.2.2.2.1]
  have hγs : ContDiff ℝ ∞ γ :=
    (contDiff_const.add E.toContinuousLinearMap.contDiff).sub
      (hg.2.2.1.smul contDiff_const)
  have hγc (z : Point (d - 1)) : c (γ z) = z := by
    have hq : γ z - p = e (WithLp.toLp 2 (z, h z)) := by
      rw [he]
      change p + E z - h z • n p - p = E z - h z • n p
      abel
    rw [show c (γ z) = φ (e.symm (γ z - p)) from rfl, hq, e.symm_apply_apply]
    rfl
  let K := fun q : Z => (γ q.fst, q.snd)
  let Q : Point d × ℝ → Z := fun yt => WithLp.toLp 2 (c yt.1, yt.2)
  have hQK (q : Z) : Q (K q) = q := by
    change WithLp.toLp 2 (c (γ q.fst), q.snd) = q
    rw [hγc]
    rfl
  let G := fun q : Z => e.symm (Φ (K q) - p)
  let W : Set Z := (γ ∘ φ) ⁻¹' U
  have hW : IsOpen W := hU.preimage (hγs.continuous.comp φ.continuous)
  have hzW : (0 : Z) ∈ W := by
    change γ (φ 0) ∈ U
    rwa [map_zero, hγ0]
  have hGs : ContDiffOn ℝ ∞ G W := by
    have h1 : ContDiffOn ℝ ∞ (γ ∘ φ) W := (hγs.comp φ.contDiff).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (n ∘ γ ∘ φ) W := hns.comp h1 (fun _ hy => hy)
    exact e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((h1.sub (τ.contDiff.contDiffOn.smul h2)).sub contDiffOn_const)
  have hG0 : fderiv ℝ G (0 : Z) = ContinuousLinearMap.id ℝ Z := by
    have hhd : HasFDerivAt h 0 (0 : Point (d - 1)) :=
      hg.2.2.2.2.1 ▸ ((hg.2.2.1.differentiable (by simp)) 0).hasFDerivAt
    have hγd : HasFDerivAt γ E.toContinuousLinearMap 0 := by
      have hh := (hasFDerivAt_const p (0 : Point (d - 1))).add
        E.toContinuousLinearMap.hasFDerivAt
      have hd := hh.sub (hhd.smul (hasFDerivAt_const (n p) _))
      change HasFDerivAt γ _ _ at hd
      simpa only [zero_smul, zero_add, zero_smulRight, sub_zero, hg.2.2.2.1] using hd
    have hdγ : HasFDerivAt (γ ∘ φ) (E.toContinuousLinearMap.comp φ) (0 : Z) := by
      simpa only [map_zero] using hγd.comp (0 : Z) φ.hasFDerivAt
    have hnAt := (hns.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hdN : DifferentiableAt ℝ (n ∘ γ ∘ φ) (0 : Z) := by
      apply DifferentiableAt.comp _ _ hdγ.differentiableAt
      simpa only [Function.comp_apply, map_zero, hγ0] using hnAt
    have hF := (hdγ.sub (τ.hasFDerivAt.smul hdN.hasFDerivAt)).sub (hasFDerivAt_const p _)
    have hbase : HasFDerivAt (fun q => Φ (K q) - p)
        (e.toContinuousLinearEquiv : Z →L[ℝ] Point d) (0 : Z) := by
      have hlin : E.toContinuousLinearMap.comp φ - τ.smulRight (n p) =
          (e.toContinuousLinearEquiv : Z →L[ℝ] Point d) := by
        ext1 q
        exact (he q).symm
      change HasFDerivAt (fun q => Φ (K q) - p) _ _ at hF
      simpa only [map_zero, zero_smul, zero_add, sub_zero, Function.comp_apply, hγ0, hlin] using hF
    have hh := (e.symm.toContinuousLinearEquiv : Point d →L[ℝ] Z).hasFDerivAt.comp (0 : Z) hbase
    change HasFDerivAt G _ _ at hh
    rw [hh.fderiv]
    ext1 q
    exact e.symm_apply_apply q
  let w := fun z => Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2)
  have hwc : Continuous w :=
    Real.continuous_sqrt.comp (continuous_const.add ((hg.2.2.1.continuous_fderiv (by simp)).norm.pow _))
  have hwpos (z) : 0 < w z := Real.sqrt_pos.2 (by positivity)
  let j := fun q : Z => |(fderiv ℝ G q).det| / w q.fst
  have hjc : ContinuousOn j W := by
    have hdet := continuous_det.comp_continuousOn (hGs.continuousOn_fderiv_of_isOpen hW (by simp))
    exact hdet.abs.div (hwc.comp φ.continuous).continuousOn (fun q _ => (hwpos q.fst).ne')
  have hj0 : j 0 = 1 := by
    simp [j, hG0, w, hg.2.2.2.2.1, ContinuousLinearMap.det]
  let J := fun yt => W.piecewise j 1 (Q yt)
  have hc : Continuous c := φ.continuous.comp (e.symm.continuous.comp (continuous_id.sub continuous_const))
  have hQ : Continuous Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Point (d - 1)) ℝ).symm.continuous.comp
      ((hc.comp continuous_fst).prodMk continuous_snd)
  have hJ : Measurable J :=
    (hjc.measurable_piecewise continuous_const.continuousOn hW.measurableSet).comp hQ.measurable
  let N : Set Z := W ∩ j ⁻¹' Ioo (1 / 2) 2
  have hN : IsOpen N := hjc.isOpen_inter_preimage hW isOpen_Ioo
  have hzN : (0 : Z) ∈ N := by
    refine ⟨hzW, ?_⟩
    change j 0 ∈ Ioo (1 / 2) 2
    rw [hj0]
    norm_num
  have hQ0 : Q (p, 0) = 0 := by simp [Q, c]; rfl
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp (hN.preimage hQ |>.mem_nhds
    (show Q (p, 0) ∈ N by rwa [hQ0]))
  have hbN : ball p r ×ˢ Ioo (-r) r ⊆ Q ⁻¹' N := by
    rw [← show ball (0 : ℝ) r = Ioo (-r) r from by rw [Real.ball_eq_Ioo, zero_sub, zero_add],
      ball_prod_same]
    exact hrN
  let b := min r ρ
  have hb : 0 < b := lt_min hr hρ
  refine ⟨b, hb, r, hr, J, hJ, ?_, ?_⟩
  · intro yt hyt
    have hNyt := hbN ⟨ball_subset_ball (min_le_left _ _) hyt.1, hyt.2⟩
    rw [show J yt = j (Q yt) from piecewise_eq_of_mem _ _ _ hNyt.1]
    exact ⟨hNyt.2.1.le, hNyt.2.2.le⟩
  intro A hA hsub a ha har hinj
  have hγA : A ⊆ γ '' ball 0 ρ := by
    intro x hx
    have hx' : ‖e.symm (x - p)‖ < ρ := by
      rw [e.symm.norm_map, ← dist_eq_norm]
      exact ball_subset_ball (min_le_right _ _) (hsub hx).2
    have hfst : ‖(e.symm (x - p)).fst‖ ≤ ‖e.symm (x - p)‖ :=
      WithLp.norm_fst_le (Point (d - 1)) (e.symm (x - p))
    have hsnd : ‖(e.symm (x - p)).snd‖ ≤ ‖e.symm (x - p)‖ :=
      WithLp.norm_snd_le (Point (d - 1)) (e.symm (x - p))
    have hz : (e.symm (x - p)).fst ∈ ball 0 ρ := by
      rw [mem_ball, dist_zero_right]
      exact hfst.trans_lt hx'
    have ht : (e.symm (x - p)).snd ∈ Ioo (-ρ) ρ :=
      abs_lt.mp (by simpa only [Real.norm_eq_abs] using hsnd.trans_lt hx')
    exact ⟨c x, hz, (graph_frame_at_frontier hD hg e he (hsub hx).1 hz ht).symm⟩
  let X := γ ⁻¹' A ∩ ball 0 ρ
  have hX : MeasurableSet X := (hγs.continuous.measurable hA).inter measurableSet_ball
  have hγX : γ '' X = A := by
    change γ '' (γ ⁻¹' A ∩ ball 0 ρ) = A
    rw [image_preimage_inter, inter_eq_left.mpr hγA]
  have hΦ : Measurable Φ := measurable_fst.sub (measurable_snd.smul (hnm.comp measurable_fst))
  refine chart_volume_map hΦ hγs.continuous.measurable hX measurableSet_Ioo
    hwc.measurable.ennreal_ofReal (graph_area_restrict harea hd hρ hg hA hγA) e p hJ hγX
    hinj (fun z _ z' _ he' => by simpa only [hγc] using congrArg c he') ?_
  change ∀ q : Z, q ∈ (WithLp.ofLp (p := 2)) ⁻¹' (X ×ˢ Ioo 0 a) →
    DifferentiableAt ℝ G q ∧
    ENNReal.ofReal (w q.fst) * ENNReal.ofReal (J (K q)) = ENNReal.ofReal |(fderiv ℝ G q).det|
  intro q hq
  have hq' : (γ q.fst, q.snd) ∈ ball p b ×ˢ Ioo (-r) r :=
    ⟨(hsub hq.1.1).2, (neg_neg_of_pos hr).trans hq.2.1, hq.2.2.trans_le har⟩
  have hqW : q ∈ W := by
    have hh := (hbN ⟨ball_subset_ball (min_le_left _ _) hq'.1, hq'.2⟩).1
    exact hQK q ▸ hh
  have hval : J (K q) = j q := by
    change W.piecewise j 1 (Q (K q)) = j q
    rw [hQK, piecewise_eq_of_mem _ _ _ hqW]
  refine ⟨(hGs.contDiffAt (hW.mem_nhds hqW)).differentiableAt (by simp), ?_⟩
  rw [hval, ← ENNReal.ofReal_mul (hwpos q.fst).le]
  congr 1
  dsimp [j]
  field_simp [(hwpos q.fst).ne']


private abbrev collarMap {d : ℕ} (n : Point d → Point d) (yt : Point d × ℝ) : Point d :=
  collarPoint n yt.1 yt.2

private abbrev inwardBase {d : ℕ} (D : Set (Point d)) (a : ℝ) :=
  frontier D ×ˢ Ioo (0 : ℝ) a

private abbrev collarMeasure {d : ℕ} (D : Set (Point d)) (a : ℝ) :
    Measure (Point d × ℝ) :=
  (domainSurface D).prod (volume.restrict (Ioo 0 a))

private structure CollarDensity {d : ℕ} (D : Set (Point d)) (n : Point d → Point d)
    (r c C : ℝ) where
  J : Point d × ℝ → ℝ
  measurable_J : Measurable J
  bounded_J : ∀ yt ∈ inwardBase D r, c ≤ J yt ∧ J yt ≤ C
  injective : InjOn (collarMap n) (inwardBase D r)
  image : collarMap n '' inwardBase D r = boundaryStrip D r
  depth : ∀ yt ∈ inwardBase D r, infEDist (collarMap n yt) (frontier D) = ENNReal.ofReal yt.2
  measure_formula : ∀ a : ℝ, 0 < a → a ≤ r →
    AEMeasurable (collarMap n) (collarMeasure D a) ∧
    Measure.map (collarMap n) ((collarMeasure D a).withDensity (fun yt => ENNReal.ofReal (J yt))) =
      volume.restrict (boundaryStrip D a)

private theorem glue_collar_charts {d N : ℕ} {D : Set (Point d)} [SFinite (domainSurface D)]
    {Φ : Point d × ℝ → Point d} (hΦ : Measurable Φ)
    {A : Fin N → Set (Point d)} (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) (hcover : ⋃ i, A i = frontier D)
    {a : ℝ} (hinj : InjOn Φ (inwardBase D a))
    (hm : ∀ i, MeasurableSet (Φ '' (A i ×ˢ Ioo 0 a)))
    {J : Point d × ℝ → ℝ} {Jloc : Fin N → Point d × ℝ → ℝ}
    (hJ : ∀ i, EqOn J (Jloc i) (A i ×ˢ Ioo 0 a))
    (hchart : ∀ i, Measure.map Φ ((((domainSurface D).restrict (A i)).prod
        (volume.restrict (Ioo 0 a))).withDensity (fun yt => ENNReal.ofReal (Jloc i yt))) =
      volume.restrict (Φ '' (A i ×ˢ Ioo 0 a))) :
    Measure.map Φ ((collarMeasure D a).withDensity (fun yt => ENNReal.ofReal (J yt))) =
      volume.restrict (Φ '' inwardBase D a) := by
  have hsub (i : Fin N) : A i ⊆ frontier D := by
    rw [← hcover]
    exact subset_iUnion _ i
  have hσ : domainSurface D = Measure.sum (fun i => (domainSurface D).restrict (A i)) := by
    rw [← Measure.restrict_iUnion hdis hA, hcover]
    exact (Measure.restrict_restrict_of_subset subset_rfl).symm
  have hiUnion : Φ '' inwardBase D a = ⋃ i, Φ '' (A i ×ˢ Ioo 0 a) := by
    change Φ '' (frontier D ×ˢ Ioo 0 a) = _
    rw [← hcover, iUnion_prod_const, image_iUnion]
  have hdi : Pairwise (fun i j => Disjoint (Φ '' (A i ×ˢ Ioo 0 a)) (Φ '' (A j ×ˢ Ioo 0 a))) := fun i j hij =>
    (((hdis hij).set_prod_left _ _) : Disjoint (A i ×ˢ Ioo 0 a) (A j ×ˢ Ioo 0 a)).image
      hinj (prod_mono_left (hsub i)) (prod_mono_left (hsub j))
  change Measure.map Φ (((domainSurface D).prod (volume.restrict (Ioo 0 a))).withDensity _) = _
  rw [hσ, Measure.prod_sum_left, withDensity_sum, Measure.map_sum hΦ.aemeasurable,
    hiUnion, Measure.restrict_iUnion hdi hm]
  congr 1
  funext i
  -- The reference surface restriction in this summand is concentrated on its chart piece.
  rw [← hchart i]
  congr 1
  apply withDensity_congr_ae
  rw [Measure.prod_restrict]
  exact ae_restrict_of_forall_mem ((hA i).prod measurableSet_Ioo) fun yt hyt =>
    congrArg ENNReal.ofReal (hJ i hyt)


private theorem reference_density (hGraph : GraphSurfaceArea.Stmt) (hSurface : DomainSurfaceBall.Stmt)
    {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ r > 0, r ≤ 1 ∧ ∃ n : Point d → Point d, EqOn n Ω.normal (frontier Ω.interior) ∧
      Measurable n ∧ Nonempty (CollarDensity Ω.interior n r (1 / 2) 2) := by
  classical
  let D := Ω.interior
  let B := frontier D
  have hB : IsCompact B := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (Ω.bounded.closure.subset frontier_subset_closure)
  have hclass : InDomainClass Ω D Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [D, dilatedDomain], by simp [EqOn]⟩
  obtain ⟨hDo, _, _, _, hnormal, _⟩ := DomainClassBasic.proof Ω D Ω.normal hd hclass
  obtain ⟨C₀, _, hSurface₀⟩ := hSurface Ω hd
  let : IsLocallyFiniteMeasure (domainSurface D) :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos,
      (hSurface₀ D Ω.normal hclass x 1 one_pos).trans_lt ENNReal.ofReal_lt_top⟩⟩
  obtain ⟨r₀, hr₀, hr₀₁, hV, g, hg, hleft, hright, hmaps, hside⟩ :=
    reference_signed_collar Ω
  let S₀ := B ×ˢ Ioo (-r₀) r₀
  let V := collarMap Ω.normal '' S₀
  obtain ⟨U, hUo, hU, hns⟩ := Ω.smoothNormal
  let n := U.piecewise Ω.normal 0
  have hEq : EqOn n Ω.normal U := piecewise_eqOn _ _ _
  have hEqB : EqOn n Ω.normal B := hEq.mono hU
  have hns' : ContDiffOn ℝ ∞ n U := hns.congr hEq
  have hn : Measurable n := hns.continuousOn.measurable_piecewise continuous_const.continuousOn hUo.measurableSet
  let Φ := collarMap n
  have hΦ : Measurable Φ := measurable_fst.sub (measurable_snd.smul (hn.comp measurable_fst))
  have hΦEq : EqOn Φ (collarMap Ω.normal) (B ×ˢ (univ : Set ℝ)) :=
    fun yt hyt => by simp only [Φ, collarMap, collarPoint, hEqB hyt.1]
  have hVeq : Φ '' S₀ = V := image_congr (hΦEq.mono (prod_mono_right (subset_univ _)))
  have hleft' : LeftInvOn g Φ S₀ := fun yt hyt => by
    rw [hΦEq ⟨hyt.1, trivial⟩]
    exact hleft hyt
  have hright' : RightInvOn g Φ V := fun x hx => by
    rw [hΦEq ⟨(hmaps hx).1, trivial⟩]
    exact hright hx
  obtain ⟨ρ, M, hρ, _, _, hlocal⟩ := DomainClassCharts.proof Ω hd
  have hl (p : B) : ∃ b > 0, ∃ r > 0, ∃ J : Point d × ℝ → ℝ, Measurable J ∧
      (∀ yt ∈ ball p.1 b ×ˢ Ioo (-r) r, 1 / 2 ≤ J yt ∧ J yt ≤ 2) ∧
      ∀ (A : Set (Point d)), MeasurableSet A → A ⊆ B ∩ ball p.1 b →
        ∀ a : ℝ, 0 < a → a ≤ r → InjOn Φ (A ×ˢ Ioo 0 a) →
          Measure.map Φ ((((domainSurface D).restrict A).prod (volume.restrict (Ioo 0 a))).withDensity
            (fun yt => ENNReal.ofReal (J yt))) = volume.restrict (Φ '' (A ×ˢ Ioo 0 a)) := by
    obtain ⟨E, h, hG, _⟩ := hlocal D Ω.normal hclass p p.2
    exact chart_collar_density hGraph hd hDo hn hUo (hU p.2) hns' hρ
      (by simpa only [hEqB p.2] using (show BoundaryGraph D p.1 (n p.1) ρ E h from hEqB p.2 ▸ hG))
  choose b hb width hw J hJ hJbounds hchart using hl
  have hcover₀ : B ⊆ ⋃ p : B, ball p.1 (b p) := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hb ⟨p, hp⟩)⟩
  obtain ⟨s, hs⟩ := hB.elim_finite_subcover (fun p : B => ball p.1 (b p))
    (fun _ => isOpen_ball) hcover₀
  let ix := s.equivFin.symm
  let p (i : Fin s.card) : B := ix i
  let P (i : Fin s.card) := B ∩ ball (p i).1 (b (p i))
  let A := disjointed P
  have hAcover : ⋃ i, A i = B := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hzs, hz'⟩ := mem_iUnion.mp hz
    obtain ⟨i, hi⟩ := ix.surjective ⟨z, hzs⟩
    exact mem_iUnion.mpr ⟨i, ⟨hx, by simpa only [p, hi] using hz'⟩⟩
  have hA (i) : MeasurableSet (A i) := by
    rw [show A i = disjointed P i from rfl, disjointed_eq_inter_compl]
    exact (isClosed_frontier.measurableSet.inter measurableSet_ball).inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        (isClosed_frontier.measurableSet.inter measurableSet_ball).compl)
  have hAsub (i) : A i ⊆ P i := disjointed_subset _ _
  have hAdis : Pairwise (fun i j => Disjoint (A i) (A j)) := disjoint_disjointed P
  let widths : Fin (s.card + 1) → ℝ := Fin.cases r₀ (fun i : Fin s.card => width (p i))
  let r := Finset.univ.inf' Finset.univ_nonempty widths
  have hr : 0 < r := (Finset.lt_inf'_iff _).mpr (fun i _ =>
    Fin.cases (motive := fun i => 0 < widths i) hr₀ (fun j => hw (p j)) i)
  have hrr₀ : r ≤ r₀ := Finset.inf'_le widths (Finset.mem_univ (0 : Fin (s.card + 1)))
  have hrr (i : Fin s.card) : r ≤ width (p i) := Finset.inf'_le widths (Finset.mem_univ i.succ)
  let J' := fun yt => ∑ i : Fin s.card, (A i ×ˢ (univ : Set ℝ)).indicator (J (p i)) yt
  have hJm : Measurable J' :=
    Finset.measurable_sum _ (fun i _ => (hJ (p i)).indicator ((hA i).prod MeasurableSet.univ))
  have hJ' (i) : EqOn J' (J (p i)) (A i ×ˢ (univ : Set ℝ)) := by
    intro yt hyt
    change (∑ j : Fin s.card, (A j ×ˢ (univ : Set ℝ)).indicator (J (p j)) yt) = _
    rw [Finset.sum_eq_single i, indicator_of_mem hyt]
    · intro j _ hij
      exact indicator_of_notMem (fun hyp => Set.disjoint_left.mp (hAdis hij) hyp.1 hyt.1) _
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  have haS {a : ℝ} (ha : a ≤ r) : inwardBase D a ⊆ S₀ :=
    prod_mono_right (Ioo_subset_Ioo (neg_nonpos.mpr hr₀.le) (ha.trans hrr₀))
  have hinj : InjOn Φ (inwardBase D r) := hleft'.injOn.mono (haS le_rfl)
  have hinto : MapsTo Φ (inwardBase D r) D := fun yt hyt =>
    (hΦEq ⟨hyt.1, trivial⟩).symm ▸ (hside yt (haS le_rfl hyt)).mpr hyt.2.1
  have hnormal' (y : Point d) (hy : y ∈ frontier D) :
      ‖n y‖ = 1 ∧ D ⊆ halfSpace (n y) (inner ℝ y (n y)) := by
    rw [hEqB hy]
    exact hnormal y hy
  have hgeom {a : ℝ} (ha : a ≤ r) := inward_collar_image hDo hnormal' ha hinj hinto
  let g' := V.piecewise g 0
  have hg' : Measurable g' :=
    hg.continuousOn.measurable_piecewise continuous_const.continuousOn hV.measurableSet
  have hgV : EqOn g' g V := piecewise_eqOn _ _ _
  refine ⟨r, hr, hrr₀.trans hr₀₁, n, hEqB, hn,
    ⟨⟨J', hJm, ?_, hinj, (hgeom le_rfl).1, (hgeom le_rfl).2, ?_⟩⟩⟩
  · intro yt hyt
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hAcover.symm ▸ hyt.1 : yt.1 ∈ ⋃ i, A i)
    rw [hJ' i ⟨hi, trivial⟩]
    exact hJbounds (p i) yt ⟨(hAsub i hi).2, (neg_neg_of_pos (hw (p i))).trans hyt.2.1,
      hyt.2.2.trans_le (hrr i)⟩
  · intro a ha har
    refine ⟨hΦ.aemeasurable, ?_⟩
    have hAi (i) : A i ×ˢ Ioo (0 : ℝ) a ⊆ inwardBase D a :=
      prod_mono_left fun _ hy => (hAsub i hy).1
    have hIni : InjOn Φ (inwardBase D a) := hleft'.injOn.mono (haS har)
    have hImg (i) : Φ '' (A i ×ˢ Ioo 0 a) = V ∩ g' ⁻¹' (A i ×ˢ Ioo 0 a) := by
      ext x
      constructor
      · rintro ⟨yt, hyt, rfl⟩
        have hp' := haS har (hAi i hyt)
        have hV' : Φ yt ∈ V := hVeq ▸ mem_image_of_mem Φ hp'
        refine ⟨hV', ?_⟩
        rw [mem_preimage, hgV hV', hleft' hp']
        exact hyt
      · rintro ⟨hxV, hxS⟩
        rw [mem_preimage, hgV hxV] at hxS
        exact ⟨g x, hxS, hright' hxV⟩
    have hm (i) : MeasurableSet (Φ '' (A i ×ˢ Ioo 0 a)) := by
      rw [hImg]
      exact hV.measurableSet.inter (((hA i).prod measurableSet_Ioo).preimage hg')
    rw [← (hgeom har).1]
    exact glue_collar_charts hΦ hA hAdis hAcover hIni hm
      (fun i => (hJ' i).mono (prod_mono_right (subset_univ _)))
      (fun i => hchart (p i) (A i) (hA i) (hAsub i) a ha (har.trans (hrr i))
        (hIni.mono (hAi i)))


private theorem ae_collar_base {d : ℕ} (D : Set (Point d)) (a : ℝ) :
    ∀ᵐ yt ∂collarMeasure D a, yt ∈ inwardBase D a := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem
    (isClosed_frontier.measurableSet.prod measurableSet_Ioo)).mpr
  refine (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx => ?_
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ⟨hx, ht⟩

private def CollarDensity.congr_normal {d : ℕ} {D : Set (Point d)} {n m : Point d → Point d}
    {r c C : ℝ} (K : CollarDensity D n r c C) (heq : EqOn m n (frontier D)) :
    CollarDensity D m r c C := by
  have hEq (a : ℝ) : EqOn (collarMap m) (collarMap n) (inwardBase D a) :=
    fun yt hyt => by simp only [collarMap, collarPoint, heq hyt.1]
  refine ⟨K.J, K.measurable_J, K.bounded_J, K.injective.congr (hEq r).symm,
    (image_congr (hEq r)).trans K.image, ?_, ?_⟩
  · intro yt hyt
    rw [hEq r hyt]
    exact K.depth yt hyt
  · intro a ha har
    have hAE : collarMap m =ᵐ[collarMeasure D a] collarMap n :=
      (ae_collar_base D a).mono (hEq a)
    obtain ⟨hm, hmap⟩ := K.measure_formula a ha har
    exact ⟨hm.congr hAE.symm,
      (Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_eq hAE)).trans hmap⟩

private theorem halfSpace_frontier {d : ℕ} {ν : Point d} (hν : ‖ν‖ = 1) (a : ℝ) :
    frontier (halfSpace ν a) = {x | inner ℝ x ν = a} := by
  let L := innerSL ℝ ν
  have hsurj : Function.Surjective L := by
    intro t
    exact ⟨t • ν, by simp [L, hν]⟩
  have hOpen := L.isOpenMap hsurj
  have hL : halfSpace ν a = L ⁻¹' Iio a := by
    ext x
    exact iff_of_eq (congrArg (· < a) (real_inner_comm ν x))
  rw [hL, ← hOpen.preimage_frontier_eq_frontier_preimage L.continuous, frontier_Iio]
  ext x
  exact iff_of_eq (congrArg (· = a) (real_inner_comm x ν))

private theorem flat_density {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    {ν : Point d} (hν : ‖ν‖ = 1) (b r : ℝ) :
    Nonempty (CollarDensity (halfSpace ν b) (fun _ => ν) r (1 / 2) 2) := by
  let D := halfSpace ν b
  let B := frontier D
  let p := b • ν
  have hB : B = {x | inner ℝ x ν = b} := halfSpace_frontier hν b
  have hmem (x : Point d) : x ∈ B ↔ inner ℝ x ν = b := by rw [hB]; rfl
  have hp : inner ℝ p ν = b := by simp [p, real_inner_smul_left, hν]
  have hpB : p ∈ B := (hmem p).mpr hp
  have hclass : InDomainClass Ω D (fun _ => ν) := Or.inr (Or.inl ⟨ν, hν, b, rfl, by simp [EqOn]⟩)
  obtain ⟨ρ, M, _, _, _, hlocal⟩ := DomainClassCharts.proof Ω hd
  obtain ⟨E, h, hG, _⟩ := hlocal D (fun _ => ν) hclass p hpB
  obtain ⟨e, he⟩ := exists_normal_frame ν E hν hG.2.1
  let γ := fun z : Point (d - 1) => p + E z
  let Φ : Point d × ℝ → Point d := collarMap (fun _ => ν)
  have hco (q : CollarParameters (d - 1)) :
      inner ℝ (p + e q) ν = b - q.snd := by
    have ho : inner ℝ (E q.fst) ν = 0 := by
      have heq : E q.fst ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨q.fst, rfl⟩
      rwa [hG.2.1] at heq
    rw [he, inner_add_left, inner_sub_left, hp, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hν, one_pow, mul_one, ho, zero_sub, ← sub_eq_add_neg]
  have hrange : range γ = B := by
    ext x
    obtain ⟨q, hq⟩ := e.surjective (x - p)
    have hx : x = p + e q := by rw [hq]; abel
    rw [hx, hmem, hco]
    constructor
    · rintro ⟨z, hz⟩
      have hq' : q = WithLp.toLp 2 (z, 0) := by
        apply e.injective
        rw [he (WithLp.toLp 2 (z, 0))]
        change e q = E z - (0 : ℝ) • ν
        have hzz : p + E z = p + e q := hz
        simpa only [zero_smul, sub_zero] using (add_left_cancel hzz).symm
      rw [hq']
      exact sub_zero _
    · intro hz
      have ht : q.snd = 0 := by linarith
      exact ⟨q.fst, by rw [he, ht, zero_smul, sub_zero]⟩
  have hγX : γ '' univ = B := by rwa [image_univ]
  have hγ : Isometry γ := (IsometryEquiv.addLeft p).isometry.comp E.isometry
  have harea : Measure.map γ (volume : Measure (Point (d - 1))) = domainSurface D := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hγ.map_euclideanHausdorffMeasure,
      hrange, domainSurface]
  have hΦm : Measurable Φ := measurable_fst.sub (measurable_snd.smul measurable_const)
  have hinj : InjOn Φ (B ×ˢ (univ : Set ℝ)) := by
    intro yt hy yt' hy' heq
    have hyB : inner ℝ yt.1 ν = b := (hmem yt.1).mp hy.1
    have hyB' : inner ℝ yt'.1 ν = b := (hmem yt'.1).mp hy'.1
    have hde (u : Point d × ℝ) (hu : inner ℝ u.1 ν = b) :
        inner ℝ (Φ u) ν = b - u.2 := by
      simp [Φ, collarPoint, inner_sub_left, real_inner_smul_left, hu, hν]
    have he' := congrArg (fun x => inner ℝ x ν) heq
    rw [hde _ hyB, hde _ hyB'] at he'
    have ht : yt.2 = yt'.2 := by linarith
    refine Prod.ext ?_ ht
    change yt.1 - yt.2 • ν = yt'.1 - yt'.2 • ν at heq
    rw [ht] at heq
    exact sub_left_inj.mp heq
  have hDo : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hnormal (y : Point d) (hy : y ∈ B) :
      ‖ν‖ = 1 ∧ D ⊆ halfSpace ν (inner ℝ y ν) := ⟨hν, by
    rw [(hmem y).mp hy]⟩
  have hinto (a : ℝ) : MapsTo Φ (inwardBase D a) D := by
    intro yt hyt
    have hy : inner ℝ yt.1 ν = b := (hmem yt.1).mp hyt.1
    change inner ℝ (yt.1 - yt.2 • ν) ν < b
    rw [inner_sub_left, real_inner_smul_left, hy, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    exact sub_lt_self _ hyt.2.1
  have hgeom (a : ℝ) := inward_collar_image hDo hnormal (le_refl a)
    (hinj.mono (prod_mono_right (subset_univ _))) (hinto a)
  refine ⟨⟨1, measurable_const, fun _ _ => by norm_num,
    hinj.mono (prod_mono_right (subset_univ _)), (hgeom r).1, (hgeom r).2, ?_⟩⟩
  intro a ha har
  refine ⟨hΦm.aemeasurable, ?_⟩
  have harea' : Measure.map γ ((volume.restrict univ).withDensity 1) =
      (domainSurface D).restrict B := by
    rw [Measure.restrict_univ, withDensity_one, harea]
    exact (Measure.restrict_restrict_of_subset subset_rfl).symm
  rw [← (hgeom a).1]
  change Measure.map Φ (((domainSurface D).prod (volume.restrict (Ioo 0 a))).withDensity
    (fun _ => ENNReal.ofReal 1)) = _
  have hσ : (domainSurface D).restrict B = domainSurface D :=
    Measure.restrict_restrict_of_subset subset_rfl
  rw [← hσ]
  have hG : (fun q : CollarParameters (d - 1) => e.symm (Φ (γ q.fst, q.snd) - p)) = id := by
    funext q
    have hq : p + E q.fst - q.snd • ν - p = e q := by rw [he]; abel
    change e.symm (p + E q.fst - q.snd • ν - p) = q
    rw [hq, e.symm_apply_apply]
  apply chart_volume_map hΦm hγ.continuous.measurable MeasurableSet.univ measurableSet_Ioo
    (w := 1) measurable_const harea' e p measurable_const hγX
    (hinj.mono (prod_mono_right (subset_univ _))) hγ.injective.injOn
  change ∀ q ∈ (WithLp.ofLp (p := 2)) ⁻¹' (univ ×ˢ Ioo 0 a),
    DifferentiableAt ℝ (fun q : CollarParameters (d - 1) => e.symm (Φ (γ q.fst, q.snd) - p)) q ∧
      1 * ENNReal.ofReal 1 =
        ENNReal.ofReal |(fderiv ℝ (fun q : CollarParameters (d - 1) =>
          e.symm (Φ (γ q.fst, q.snd) - p)) q).det|
  intro q hq
  rw [hG]
  simp [ContinuousLinearMap.det]


open scoped Pointwise in
private theorem hausdorff_restrict_dilate {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (k : ℕ) {s : ℝ} (hs : 0 < s) (z : F) (A : Set F) :
    let e : F ≃ᵈ F := DilationEquiv.smulTorsor z hs.ne'
    (Measure.euclideanHausdorffMeasure k).restrict (e '' A) =
      ENNReal.ofReal (s ^ k) • Measure.map e ((Measure.euclideanHausdorffMeasure k).restrict A) := by
  intro e
  have he (T : Set F) : e '' T = (fun x => x + z) '' (s • T) := by
    rw [← image_smul, image_image]
    rfl
  have hm (T : Set F) : Measure.euclideanHausdorffMeasure k (e '' T) =
      ENNReal.ofReal (s ^ k) * Measure.euclideanHausdorffMeasure k T := by
    rw [he]
    change Measure.euclideanHausdorffMeasure k ((IsometryEquiv.addRight z) '' (s • T)) = _
    rw [(IsometryEquiv.addRight z).isometry.euclideanHausdorffMeasure_image,
      Measure.euclideanHausdorffMeasure_smul₀ k hs.ne']
    change (‖s‖₊ : ℝ≥0∞) ^ k * Measure.euclideanHausdorffMeasure k T = _
    have hn : (‖s‖₊ : ℝ≥0∞) = ENNReal.ofReal s := by
      simpa only [enorm_eq_nnnorm, Real.norm_of_nonneg hs.le] using (ofReal_norm s).symm
    rw [hn, ENNReal.ofReal_pow hs.le]
  ext T hT
  have hem : Measurable e := e.toHomeomorph.continuous.measurable
  change (Measure.euclideanHausdorffMeasure k).restrict (e '' A) T =
    (ENNReal.ofReal (s ^ k) • Measure.map e ((Measure.euclideanHausdorffMeasure k).restrict A)) T
  rw [Measure.restrict_apply hT, Measure.smul_apply, Measure.map_apply hem hT,
    Measure.restrict_apply (hem hT), ← image_preimage_inter, hm]
  rfl

private theorem measurableEquiv_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (Measure.map e μ).withDensity (f ∘ e.symm) = Measure.map e (μ.withDensity f) := by
  simpa only [withDensity_one, Pi.one_apply, one_mul, Function.comp_apply, e.symm_apply_apply] using
    map_mul_density (μ := μ) e.measurable (u := (1 : α → ℝ≥0∞)) measurable_const
      (hf.comp e.symm.measurable)

private theorem dilate_density {d : ℕ} (hd : 2 ≤ d) {D : Set (Point d)}
    [SFinite (domainSurface D)] {n : Point d → Point d} (hn : Measurable n)
    {r c C : ℝ} (K : CollarDensity D n r c C) (hr : 0 ≤ r) {s : ℝ} (hs : 1 ≤ s) (z : Point d) :
    let e : Point d ≃ᵈ Point d := DilationEquiv.smulTorsor z (show s ≠ 0 by linarith)
    Nonempty (CollarDensity (e '' D) (n ∘ e.symm) r c C) := by
  intro e
  have hs₀ : 0 < s := by linarith
  let l : ℝ ≃ᵈ ℝ := DilationEquiv.smulTorsor 0 hs₀.ne'
  let Q := (e.toHomeomorph.toMeasurableEquiv).prodCongr (l.toHomeomorph.toMeasurableEquiv)
  let D' := e '' D
  let n' := n ∘ e.symm
  let Φ := collarMap n
  let Φ' := collarMap n'
  have he (x : Point d) : e x = s • x + z := rfl
  have hl (t : ℝ) : l t = s * t := by change s * t + 0 = _; rw [add_zero]
  have hfront : e '' frontier D = frontier D' := e.toHomeomorph.image_frontier _
  have hI (a : ℝ) : l '' Ioo 0 (a / s) = Ioo 0 a := by
    ext u
    obtain ⟨t, rfl⟩ := l.surjective u
    rw [l.injective.mem_set_image, hl]
    constructor
    · intro ht
      refine ⟨mul_pos hs₀ ht.1, ?_⟩
      simpa [mul_comm s t] using (lt_div_iff₀ hs₀).mp ht.2
    · intro ht
      exact ⟨pos_of_mul_pos_right ht.1 hs₀.le,
        (lt_div_iff₀ hs₀).mpr (by simpa [mul_comm s t] using ht.2)⟩
  have hbase (a : ℝ) : Q '' inwardBase D (a / s) = inwardBase D' a := by
    change Prod.map e l '' (frontier D ×ˢ Ioo 0 (a / s)) = _
    rw [prodMap_image_prod, hfront, hI]
  have hPhi : Φ' ∘ Q = e ∘ Φ := by
    funext yt
    change e yt.1 - l yt.2 • n (e.symm (e yt.1)) = e (yt.1 - yt.2 • n yt.1)
    rw [e.symm_apply_apply, he, hl, he, smul_sub, smul_smul]
    abel
  have hPhi' (yt) : Φ' (Q yt) = e (Φ yt) := congrFun hPhi yt
  have hed (x y : Point d) : edist (e x) (e y) = ENNReal.ofReal s * edist x y := by
    rw [he, he]
    change edist ((IsometryEquiv.addRight z) (s • x)) ((IsometryEquiv.addRight z) (s • y)) = _
    rw [(IsometryEquiv.addRight z).isometry.edist_eq, edist_smul₀]
    change (‖s‖₊ : ℝ≥0∞) * edist x y = _
    have hn : (‖s‖₊ : ℝ≥0∞) = ENNReal.ofReal s := by
      simpa only [enorm_eq_nnnorm, Real.norm_of_nonneg hs₀.le] using (ofReal_norm s).symm
    rw [hn]
  have hinf (x : Point d) : infEDist (e x) (frontier D') =
      ENNReal.ofReal s * infEDist x (frontier D) := by
    rw [← hfront]
    simp only [infEDist, iInf_image, hed,
      ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hs₀) ENNReal.ofReal_ne_top]
  have hStrip (a : ℝ) : e '' boundaryStrip D (a / s) = boundaryStrip D' a := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    change (x ∈ D ∧ infEDist x (frontier D) < ENNReal.ofReal (a / s)) ↔
      (e x ∈ D' ∧ infEDist (e x) (frontier D') < ENNReal.ofReal a)
    rw [hinf, show e x ∈ D' ↔ x ∈ D from e.injective.mem_set_image]
    have ha' : ENNReal.ofReal a = ENNReal.ofReal s * ENNReal.ofReal (a / s) := by
      rw [← ENNReal.ofReal_mul hs₀.le, mul_div_cancel₀ a hs₀.ne']
    rw [ha']
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h
      simpa only [mul_comm (ENNReal.ofReal s)] using
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_ne_zero_iff.mpr hs₀) ENNReal.ofReal_ne_top h
    · intro h
      by_contra! h'
      exact h.not_ge (by gcongr)
  have hImage {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
      Φ '' inwardBase D (a / s) = boundaryStrip D (a / s) := by
    have hle : a / s ≤ r := (div_le_self ha hs).trans har
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨yt, hyt, rfl⟩
      have hyt' : yt ∈ inwardBase D r := prod_mono_right (Ioo_subset_Ioo_right hle) hyt
      have hm : Φ yt ∈ boundaryStrip D r := K.image ▸ mem_image_of_mem Φ hyt'
      refine ⟨hm.1, ?_⟩
      rw [K.depth yt hyt']
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hyt.2.1.le).mpr hyt.2.2
    · intro x hx
      obtain ⟨yt, hyt, rfl⟩ := K.image.symm ▸
        (show x ∈ boundaryStrip D r from ⟨hx.1, hx.2.trans_le (ENNReal.ofReal_le_ofReal hle)⟩)
      refine mem_image_of_mem Φ ⟨hyt.1, hyt.2.1, ?_⟩
      have hlt := hx.2
      change infEDist (Φ yt) (frontier D) < ENNReal.ofReal (a / s) at hlt
      rw [K.depth yt hyt] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hyt.2.1.le).mp hlt
  have hΦn : Measurable Φ' := measurable_fst.sub (measurable_snd.smul
    ((hn.comp e.toHomeomorph.symm.continuous.measurable).comp measurable_fst))
  have hΦm : Measurable Φ := measurable_fst.sub (measurable_snd.smul (hn.comp measurable_fst))
  let J' := K.J ∘ Q.symm
  have hpre {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
      MapsTo Q.symm (inwardBase D' a) (inwardBase D r) := by
    rw [← hbase]
    rintro _ ⟨yt, hyt, rfl⟩
    rw [Q.symm_apply_apply]
    exact prod_mono_right (Ioo_subset_Ioo_right ((div_le_self ha hs).trans har)) hyt
  refine ⟨⟨J', K.measurable_J.comp Q.symm.measurable,
    fun yt hyt => K.bounded_J _ (hpre hr le_rfl hyt), ?_, ?_, ?_, ?_⟩⟩
  · intro yt hyt yt' hyt' h
    apply Q.symm.injective
    apply K.injective (hpre hr le_rfl hyt) (hpre hr le_rfl hyt')
    apply e.injective
    rw [← hPhi', ← hPhi', Q.apply_symm_apply, Q.apply_symm_apply]
    exact h
  · rw [← hbase r, image_image]
    change (Φ' ∘ Q) '' inwardBase D (r / s) = _
    rw [hPhi, show e ∘ Φ = fun q => e (Φ q) by rfl, ← image_image, hImage hr le_rfl, hStrip]
  · intro yt hyt
    obtain ⟨u, hu, rfl⟩ := (hbase r).symm ▸ hyt
    have hu' : u ∈ inwardBase D r :=
      prod_mono_right (Ioo_subset_Ioo_right (div_le_self hr hs)) hu
    change infEDist (Φ' (Q u)) (frontier D') = ENNReal.ofReal (Q u).2
    rw [hPhi', hinf, K.depth u hu', ← ENNReal.ofReal_mul hs₀.le]
    exact congrArg ENNReal.ofReal (hl u.2).symm
  · intro a ha har
    refine ⟨hΦn.aemeasurable, ?_⟩
    have hσ : domainSurface D' = ENNReal.ofReal (s ^ (d - 1)) • Measure.map e (domainSurface D) := by
      rw [domainSurface, ← hfront]
      exact hausdorff_restrict_dilate (d - 1) hs₀ z (frontier D)
    have hem : Measurable e := e.toHomeomorph.continuous.measurable
    have hlm : Measurable l := l.toHomeomorph.continuous.measurable
    have hνm : (volume : Measure ℝ).restrict (Ioo 0 a) =
        ENNReal.ofReal s • Measure.map l (volume.restrict (Ioo 0 (a / s))) := by
      have hH := hausdorff_restrict_dilate 1 hs₀ (0 : ℝ) (Ioo 0 (a / s))
      change (Measure.euclideanHausdorffMeasure 1).restrict (l '' Ioo 0 (a / s)) =
        ENNReal.ofReal (s ^ 1) • Measure.map l ((Measure.euclideanHausdorffMeasure 1).restrict _) at hH
      have hvol : (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
        simpa only [Module.finrank_self] using
          (InnerProductSpace.euclideanHausdorffMeasure_eq_volume : _ = (volume : Measure ℝ))
      simpa only [hI, pow_one, hvol] using hH
    have hμ : collarMeasure D' a =
        ENNReal.ofReal (s ^ d) • Measure.map Q (collarMeasure D (a / s)) := by
      change (domainSurface D').prod (volume.restrict (Ioo 0 a)) = _
      rw [hσ, hνm, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        Measure.map_prod_map _ _ hem hlm,
        ← ENNReal.ofReal_mul (by positivity), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rfl
    have hνvol : (volume : Measure (Point d)).restrict (boundaryStrip D' a) =
        ENNReal.ofReal (s ^ d) • Measure.map e (volume.restrict (boundaryStrip D (a / s))) := by
      have hh := hausdorff_restrict_dilate d hs₀ z (boundaryStrip D (a / s))
      change (Measure.euclideanHausdorffMeasure d).restrict (e '' boundaryStrip D (a / s)) =
        ENNReal.ofReal (s ^ d) • Measure.map e ((Measure.euclideanHausdorffMeasure d).restrict _) at hh
      simpa only [hStrip, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hh
    have hJa : Measurable (fun yt => ENNReal.ofReal (K.J yt)) := K.measurable_J.ennreal_ofReal
    have hKpush := (K.measure_formula (a / s) (div_pos ha hs₀)
      ((div_le_self ha.le hs).trans har)).2
    change Measure.map Φ' ((collarMeasure D' a).withDensity
      ((fun yt => ENNReal.ofReal (K.J yt)) ∘ Q.symm)) = _
    rw [hμ, withDensity_smul_measure, measurableEquiv_density Q _ hJa,
      Measure.map_smul _ hΦn.aemeasurable, Measure.map_map hΦn Q.measurable, hPhi,
      ← Measure.map_map hem hΦm, hKpush, hνvol]


private theorem whole_space_density {d : ℕ} (n : Point d → Point d) (r : ℝ) :
    Nonempty (CollarDensity univ n r (1 / 2) 2) := by
  have hB (a : ℝ) : inwardBase (univ : Set (Point d)) a = ∅ := by simp [inwardBase]
  have hS (a : ℝ) : boundaryStrip (univ : Set (Point d)) a = ∅ := by simp [boundaryStrip]
  have hμ (a : ℝ) : collarMeasure (univ : Set (Point d)) a = 0 := by simp [collarMeasure, domainSurface]
  refine ⟨⟨1, measurable_const, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [hB]
  · simp [hB]
  · simp [hB, hS]
  · simp [hB]
  · intro a _ _
    simp [hμ, hS]

public theorem DomainCollar.of_inputs (hGraph : GraphSurfaceArea.Stmt)
    (hSurface : DomainSurfaceBall.Stmt) : DomainCollar.Stmt := by
  intro d Ω hd
  obtain ⟨r, hr, hr₁, n₀, heq₀, hn₀, ⟨K₀⟩⟩ := reference_density hGraph hSurface Ω hd
  have hRef : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨C₀, _, hSurface₀⟩ := hSurface Ω hd
  let : IsLocallyFiniteMeasure (domainSurface Ω.interior) :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos,
      (hSurface₀ Ω.interior Ω.normal hRef x 1 one_pos).trans_lt ENNReal.ofReal_lt_top⟩⟩
  refine ⟨r, 1 / 2, 2, hr, hr₁, by norm_num, by norm_num, ?_⟩
  intro D n hD
  have hK : Nonempty (CollarDensity D n r (1 / 2) 2) := by
    rcases hD with ⟨s, hs, z, rfl, hn⟩ | ⟨ν, hν, a, rfl, hn⟩ | rfl
    · let e : Point d ≃ᵈ Point d := DilationEquiv.smulTorsor z (show s ≠ 0 by linarith)
      obtain ⟨K⟩ := dilate_density hd hn₀ K₀ hr.le hs z
      have hB : e '' frontier Ω.interior = frontier (dilatedDomain Ω s z) :=
        e.toHomeomorph.image_frontier _
      have heq : EqOn n (n₀ ∘ e.symm) (frontier (dilatedDomain Ω s z)) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := hB.symm ▸ hy
        have hy : e x ∈ frontier (dilatedDomain Ω s z) := hB ▸ mem_image_of_mem e hx
        have hh : s⁻¹ • (e x - z) = e.symm (e x) := rfl
        rw [show (n₀ ∘ e.symm) (e x) = n₀ x by rw [Function.comp_apply, e.symm_apply_apply]]
        exact (hn hy).trans ((congrArg Ω.normal (hh.trans (e.symm_apply_apply x))).trans (heq₀ hx).symm)
      exact ⟨K.congr_normal heq⟩
    · obtain ⟨K⟩ := flat_density Ω hd hν a r
      exact ⟨K.congr_normal hn⟩
    · exact whole_space_density n r
  obtain ⟨K⟩ := hK
  exact ⟨K.J, K.measurable_J, K.bounded_J, K.injective, K.image, K.depth, K.measure_formula⟩

end BoundaryLayers
