/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.SpacesSharp.Tangent
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Profile
import BoundaryLayers.Proofs.Regularity.Series.RadialQuotient
import Mathlib.Analysis.Normed.Module.Connected
import BoundaryLayers.Proofs.Regularity.SpacesBesov.Lipschitz
import BoundaryLayers.Proofs.Regularity.SpacesSharp.Differences

/-! Smoothness away from zero of the tangent of a cone. -/

open Set Filter MeasureTheory Asymptotics Topology
open scoped ContDiff

namespace BoundaryLayers.SpacesNoKink

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem smooth_radial_integral {U : Set (Point D)} (hU : IsOpen U)
    (g : Point D → ℝ → V) (M : ℕ → ℝ)
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ ∞ (g · r) U)
    (hm : ∀ j x, x ∈ U → ContinuousOn (fun r => iteratedFDeriv ℝ j (g · r) x) (Ioo 0 1))
    (hb : ∀ j r, r ∈ Ioo 0 1 → ∀ x ∈ U, ‖iteratedFDeriv ℝ j (g · r) x‖ ≤ M j) :
    ContDiffOn ℝ ∞ (fun x => ∫ r in Ioo (0 : ℝ) 1, g x r) U := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let f : Point D → V := fun x => ∫ r, g x r ∂μ
  have hae : ∀ᵐ r ∂μ, r ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hmeas (j x) (hx : x ∈ U) :
      AEStronglyMeasurable (fun r => iteratedFDeriv ℝ j (g · r) x) μ :=
    (hm j x hx).aestronglyMeasurable measurableSet_Ioo
  have heq (j x) (hx : x ∈ U) := Series.iteratedFDeriv_integral hU g M
    (hae.mono hg) hmeas (fun j => hae.mono (hb j)) j x hx
  have hd (j : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j f U) U := by
    intro x hx
    have hi : Integrable (fun r => iteratedFDeriv ℝ j (g · r) x) μ :=
      (integrable_const (M j)).mono' (hmeas j x hx) (hae.mono fun r hr => hb j r hr x hx)
    have hdr : AEStronglyMeasurable (fun r => fderiv ℝ (iteratedFDeriv ℝ j (g · r)) x) μ := by
      simp only [fderiv_iteratedFDeriv, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) =>
          Point D) V).continuous.comp_aestronglyMeasurable (hmeas (j + 1) x hx)
    have H := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y r => iteratedFDeriv ℝ j (g · r) y)
      (F' := fun y r => fderiv ℝ (iteratedFDeriv ℝ j (g · r)) y)
      (bound := fun _ => M (j + 1)) (hU.mem_nhds hx)
      (Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hmeas j y hy)) hi hdr
      (hae.mono fun r hr y hy => by rw [norm_fderiv_iteratedFDeriv]; exact hb (j + 1) r hr y hy)
      (integrable_const _)
      (hae.mono fun r hr y hy => ((hg r hr).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) |>.hasFDerivAt)
    have hEq : iteratedFDerivWithin ℝ j f U =ᶠ[𝓝 x]
        fun y => ∫ r, iteratedFDeriv ℝ j (g · r) y ∂μ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [iteratedFDerivWithin_of_isOpen j hU hy]
      exact heq j y hy
    exact (H.congr_of_eventuallyEq hEq).differentiableAt.differentiableWithinAt
  exact (contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).2
    ⟨fun j _ => (hd j).continuousOn, fun j _ => hd j⟩

private def radiusSection (r : ℝ) (u : Point D) : ℝ × Point D := (r, u)

omit [CompleteSpace V] in
private theorem section_bound {H : ℝ × Point D → V} {r : ℝ} {u : Point D}
    (hH : ContDiffOn ℝ ∞ H (polarDomain (Point D)))
    (hr : 0 < r) (hu : u ∈ annulus D) (j : ℕ) :
    iteratedFDeriv ℝ j (H ∘ radiusSection r) u =
      (iteratedFDeriv ℝ j H (r, u)).compContinuousLinearMap
        (fun _ => (0 : Point D →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Point D))) := by
  let e : Point D →L[ℝ] ℝ × Point D := (0 : Point D →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  let W := polarDomain (Point D)
  have hW : IsOpen W := Cone.isOpen_polarDomain
  have he : MapsTo e (annulus D) ((fun z : ℝ × Point D => (r, 0) + z) ⁻¹' W) :=
    fun y hy => by
      change (r, 0) + e y ∈ W
      simpa [e, W, polarDomain, annulus] using (show (r, y) ∈ W from ⟨hr, hy⟩)
  let W' := (fun z : ℝ × Point D => (r, 0) + z) ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (continuous_const.add continuous_id)
  have hH' : ContDiffOn ℝ ∞ (fun z : ℝ × Point D => H ((r, 0) + z)) W' :=
    hH.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  -- Use the full preimage to state the chain rule.
  have hpre : IsOpen (e ⁻¹' W') := hW'.preimage e.continuous
  have hh := e.iteratedFDerivWithin_comp_right hH' hW'.uniqueDiffOn
    hpre.uniqueDiffOn (he hu) (by simp : (j : ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen j hpre (he hu), iteratedFDerivWithin_of_isOpen j hW' (he hu),
    iteratedFDeriv_comp_add_left] at hh
  simpa [radiusSection, e, Function.comp_def] using hh

private noncomputable def angularTrace (B : ℝ × Point D → V) (u : Point D) : V :=
  -∫ r in Ioo (0 : ℝ) 1, fderiv ℝ B (r, u) (1, 0)

omit [CompleteSpace V] in
private theorem angularTrace_smooth {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) : ContDiffOn ℝ ∞ (angularTrace B) (annulus D) := by
  let H (z : ℝ × Point D) := fderiv ℝ B z (1, 0)
  have hsm : ContDiffOn ℝ ∞ H (polarDomain (Point D)) :=
    (hB.1.fderiv_of_isOpen Cone.isOpen_polarDomain (by simp)).clm_apply contDiffOn_const
  have hH (j : ℕ) (z) (hz : z ∈ polarDomain (Point D)) : ‖iteratedFDeriv ℝ j H z‖ ≤ b (j + 1) := by
    have hF := (hB.1.fderiv_of_isOpen Cone.isOpen_polarDomain
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contDiffAt (Cone.isOpen_polarDomain.mem_nhds hz)
    exact (norm_iteratedFDeriv_clm_apply_const (c := (1, 0)) hF (by simp)).trans
      (by simpa [Prod.norm_def, norm_iteratedFDeriv_fderiv] using hB.2.1 (j + 1) z hz)
  apply ContDiffOn.neg
  apply smooth_radial_integral (open_annulus D) (fun u r => H (r, u)) (fun j => b (j + 1))
  · intro r hr
    exact hsm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun u hu => ⟨hr.1, hu⟩)
  · intro j u hu
    let e : Point D →L[ℝ] ℝ × Point D := (0 : Point D →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
    have hcont' : ContinuousOn (fun r : ℝ => iteratedFDeriv ℝ j H (r, u)) (Ioo 0 1) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hsm Cone.isOpen_polarDomain (k := j) (by simp)).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr.1, hu⟩)
    exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin j => Point D) (fun _ : Fin j => ℝ × Point D) V (fun _ =>
          e)).continuous.comp_continuousOn hcont').congr (fun r hr => section_bound hsm hr.1 hu j)
  · intro j r hr u hu
    rw [show (fun x => H (r, x)) = H ∘ radiusSection r from rfl, section_bound hsm hr.1 hu j]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)).trans
      (hH j (r, u) ⟨hr.1, hu⟩)
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [Prod.norm_def]

private theorem angularTrace_approx {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (u : Point D) (hu : ‖u‖ = 1) :
    ∀ r > 0, ‖B (r, u) - angularTrace B u‖ ≤ b 1 * r := by
  obtain ⟨c, hc⟩ := SpacesSharp.radial_trace hB u hu
  have ha : u ∈ annulus D := by simp [annulus, hu]; norm_num
  let g (r : ℝ) := fderiv ℝ B (r, u) (1, 0)
  let f (r : ℝ) := if r = 0 then c else B (r, u)
  have hmem (r) (hr : 0 < r) : (r, u) ∈ polarDomain (Point D) := ⟨hr, ha⟩
  have hg : ContinuousOn g (Ioo 0 1) :=
    ((hB.1.fderiv_of_isOpen Cone.isOpen_polarDomain
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => hmem r hr.1)
  have hb (r) (hr : 0 < r) : ‖g r‖ ≤ b 1 := by
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa [Prod.norm_def, ← norm_iteratedFDeriv_one] using hB.2.1 1 _ (hmem r hr))
  have hd (r) (hr : 0 < r) : HasDerivAt f (g r) r := by
    have hs := ((hB.1.contDiffAt (Cone.isOpen_polarDomain.mem_nhds (hmem r hr))).differentiableAt
      (by simp)).hasFDerivAt
    apply (hs.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r u))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht
    simp [f, (mem_Ioi.mp ht).ne']
  have hfc : ContinuousOn f (Icc 0 1) := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · subst r
      have hlim : Tendsto (fun r => B (r, u)) (𝓝[>] 0) (𝓝 c) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hlim := nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ))
        have hh := (tendsto_id.mono_left hlim).const_mul (b 1)
        rw [mul_zero] at hh
        filter_upwards [self_mem_nhdsWithin, hh.eventually_lt_const hε] with t ht htε
        exact (by simpa only [dist_eq_norm] using hc t ht : dist (B (t, u)) c ≤ b 1 * t).trans_lt htε
      apply continuousWithinAt_sdiff_self.mp
      have hf0 : ContinuousWithinAt f (Ioi 0) 0 := by
        show Tendsto f (𝓝[>] 0) (𝓝 (f 0))
        rw [show f 0 = c by simp [f]]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp [f, (mem_Ioi.mp hr).ne']
      exact hf0.mono fun r hr => lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)
    · exact (hd r h).continuousAt.continuousWithinAt
  have he := Series.quotient_eq_integral one_pos hfc hg (fun r hr => hb r hr.1)
    (fun r hr => hd r hr.1)
  have hB1 : B (1, u) = 0 := hB.2.2 _ (hmem 1 one_pos) le_rfl
  have hcA : angularTrace B u = c := by
    simpa [f, hB1, g, angularTrace] using congrArg Neg.neg he.symm
  simpa only [hcA] using hc

private noncomputable def smoothConeTangent (B : ℝ × Point D → V) (x : Point D) : V :=
  ‖x‖ • angularTrace B (direction x)

omit [CompleteSpace V] in
private theorem smoothConeTangent_smooth {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) : ContDiffOn ℝ ∞ (smoothConeTangent B) ({0}ᶜ : Set (Point D)) := by
  exact Cone.norm_smooth.smul ((angularTrace_smooth hB).comp (direction_smooth D)
    (fun x hx => by change 1 / 2 < ‖direction x‖ ∧ ‖direction x‖ < 2; rw [direction_unit hx]; norm_num))

omit [CompleteSpace V] in
private theorem smoothConeTangent_homogeneous (B : ℝ × Point D → V) :
    ∀ s ≥ (0 : ℝ), ∀ x, smoothConeTangent B (s • x) = s • smoothConeTangent B x := by
  intro s hs x
  rcases hs.eq_or_lt with rfl | hs
  · simp [smoothConeTangent]
  by_cases hx : x = 0
  · simp [hx, smoothConeTangent]
  have hdir : (s * ‖x‖)⁻¹ * s = ‖x‖⁻¹ := by field_simp [hs.ne', norm_ne_zero_iff.mpr hx]
  simp only [smoothConeTangent, direction, norm_smul, Real.norm_of_nonneg hs.le, smul_smul, hdir]

private theorem smoothConeTangent_small {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (a : Point D) :
    (fun x => cone a B (a + x) - smoothConeTangent B x) =o[𝓝 0] fun x => x := by
  rw [isLittleO_iff]
  intro ε hε
  have hh := ((continuous_norm.continuousAt (x := (0 : Point D))).tendsto).const_mul (b 1)
  simp only [norm_zero, mul_zero] at hh
  filter_upwards [hh.eventually_lt_const hε] with x hx
  rcases eq_or_ne x 0 with rfl | hne
  · simp [smoothConeTangent, cone]
  have h₀ : 0 < ‖x‖ := norm_pos_iff.mpr hne
  change ‖‖a + x - a‖ • B (‖a + x - a‖, direction (a + x - a)) - smoothConeTangent B x‖ ≤ ε * ‖x‖
  simp only [smoothConeTangent, add_sub_cancel_left, ← smul_sub, norm_smul, norm_norm]
  exact (mul_le_mul_of_nonneg_left (angularTrace_approx hB _ (direction_unit hne) _ h₀) h₀.le).trans
    (by rw [mul_comm ‖x‖]; exact mul_le_mul_of_nonneg_right hx.le h₀.le)

theorem smooth_series_tangent {ι : Type} [Countable ι] {L : ℝ} {c : ℕ → ℝ}
    {a : ι → Point D} {b : ι → ℕ → ℝ} {F₀ F : Point D → V} {B : ι → ℝ × Point D → V}
    (hD : 1 ≤ D) (h : ConeSeries L c a b F₀ B F) (x : Point D) (hx : ¬ DifferentiableAt ℝ F x) :
    ∃ (T : Point D → V) (M : ℝ),
      (∀ y z, ‖F y - F z‖ ≤ M * ‖y - z‖) ∧
      (∀ s ≥ (0 : ℝ), ∀ z, T (s • z) = s • T z) ∧
      (∀ A : Point D →L[ℝ] V, T ≠ A) ∧
      ContDiffOn ℝ ∞ T {0}ᶜ ∧
      (fun z => F (x + z) - F x - T z) =o[𝓝 0] fun z => z := by
  classical
  obtain ⟨C, hC, hLip⟩ := RegSpaceLipschitz.proof D L hD
  have hF := hLip ι V c a b F₀ B F h
  have hmem : x ∈ range a := by by_contra hn; exact hx (hF.2.2.1 x hn)
  obtain ⟨i, hi⟩ := hmem
  obtain ⟨N, hN, hcone⟩ := RegConeDerivatives.proof D 1 hD
  let f j := cone (a j) (B j)
  let W j := N * (b j 0 + b j 1)
  have hW : Summable W := ((h.summable 0).add (h.summable 1)).mul_left N
  have hW₀ j : 0 ≤ W j := mul_nonneg hN.le
    (add_nonneg (Cone.profile_nonneg_of_dim hD (h.profile j) 0)
      (Cone.profile_nonneg_of_dim hD (h.profile j) 1))
  have hlip j : ∀ y z, ‖f j y - f j z‖ ≤ W j * ‖y - z‖ :=
    (hcone V (a j) (b j) (B j) (h.profile j)).2.2
  have hd j (hj : x ≠ a j) : DifferentiableAt ℝ (f j) x :=
    ((hcone V (a j) (b j) (B j) (h.profile j)).1.contDiffAt
      (isOpen_compl_singleton.mem_nhds hj)).differentiableAt (by simp)
  let R y := F y - F₀ y - f i y
  have hR : DifferentiableAt ℝ R x := by
    apply SpacesSharp.differentiableAt_of_sum (ι := {j : ι // j ∉ ({i} : Finset ι)})
      (hW.subtype _) (fun j => hW₀ j) (fun j => hlip j) x
      (fun j => hd j (fun he => j.property (Finset.mem_singleton.mpr (h.centers (he.symm.trans hi.symm)))))
    intro y
    apply (Finset.hasSum_compl_iff (f := fun j => f j y) ({i} : Finset ι)).mpr
    simpa only [Finset.sum_singleton, R, sub_add_cancel] using h.hasSum y
  have hdreg := hR.add (h.smooth.differentiable (by simp) x)
  let A := fderiv ℝ (fun y => R y + F₀ y) x
  let T := fun z => smoothConeTangent (B i) z + A z
  have hreg := hasFDerivAt_iff_isLittleO_nhds_zero.mp hdreg.hasFDerivAt
  have hzero : f i x = 0 := by simp [f, ← hi, cone]
  have hsm (i : ι) := smoothConeTangent_small (h.profile i) (a i)
  have hsm' : (fun z => f i (x + z) - smoothConeTangent (B i) z) =o[𝓝 0] fun z => z := by
    rw [← hi]
    exact hsm i
  have herr : (fun z => F (x + z) - F x - T z) =o[𝓝 0] fun z => z := by
    convert hsm'.add hreg using 1
    funext z
    change _ = (f i (x + z) - smoothConeTangent (B i) z) +
      (R (x + z) + F₀ (x + z) - (R x + F₀ x) - A z)
    dsimp only [R, T]
    rw [hzero]
    abel
  refine ⟨T, C * (c 0 + c 1), hF.2.1, ?_, ?_,
    (smoothConeTangent_smooth (h.profile i)).add A.contDiff.contDiffOn, herr⟩
  · intro s hs z
    change smoothConeTangent (B i) (s • z) + A (s • z) = s • (smoothConeTangent (B i) z + A z)
    rw [smoothConeTangent_homogeneous _ s hs, map_smul, smul_add]
  · intro P he
    exact hx (hasFDerivAt_iff_isLittleO_nhds_zero.mpr (by
      simpa only [← congrFun he] using herr) : HasFDerivAt F P x).differentiableAt

omit [CompleteSpace V] in
theorem affine_derivative_eval (f : Point D → V) (j : ℕ) (a x : Point D) (r : ℝ)
    (hr : r ≠ 0) (v : Fin j → Point D) :
    iteratedFDeriv ℝ j (fun y => f (a + r • y)) x v =
      r ^ j • iteratedFDeriv ℝ j f (a + r • x) v := by
  let e : Point D ≃L[ℝ] Point D := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  have he : (fun y => f (a + r • y)) = (fun z => f (a + z)) ∘ e := rfl
  have h := e.iteratedFDerivWithin_comp_right (fun z => f (a + z)) uniqueDiffOn_univ
    (mem_univ (e x)) j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_left] at h
  rw [he, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (iteratedFDeriv ℝ j f (a + r • x)) (fun i => r • v i) = _
  simp [ContinuousMultilinearMap.map_smul_univ]

omit [CompleteSpace V] in
theorem nonzero_tangent_derivative (hD : 2 ≤ D) {T : Point D → V}
    (hT : ContDiffOn ℝ ∞ T {0}ᶜ) (hhom : ∀ s ≥ (0 : ℝ), ∀ x, T (s • x) = s • T x)
    (hnon : ∀ A : Point D →L[ℝ] V, T ≠ A) (j : ℕ) (hj : 2 ≤ j) :
    ∃ x ≠ (0 : Point D), ∃ v, iteratedFDeriv ℝ j T x v ≠ 0 := by
  classical
  let U : Set (Point D) := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hdim : 1 < Module.rank ℝ (Point D) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_of_succ_le hD
  have hcon : IsPreconnected U := (isConnected_compl_singleton_of_one_lt_rank hdim 0).isPreconnected
  have hsm (x) (hx : x ≠ 0) := hT.contDiffAt (hU.mem_nhds hx)
  have hscale (n) (x : Point D) (hx : x ≠ 0) (v : Fin n → Point D) :
      (2 : ℝ) ^ n • iteratedFDeriv ℝ n T ((2 : ℝ) • x) v =
        (2 : ℝ) • iteratedFDeriv ℝ n T x v := by
    have H := affine_derivative_eval T n 0 x 2 (by norm_num) v
    have he : (fun y => T ((2 : ℝ) • y)) = fun y => (2 : ℝ) • T y :=
      funext (hhom 2 (by norm_num))
    simp only [zero_add] at H
    rw [he, iteratedFDeriv_const_smul_apply' ((hsm x hx).of_le (by simp))] at H
    exact H.symm
  have hdesc (n : ℕ) (hn : 2 ≤ n) (hzero : ∀ x ∈ U, iteratedFDeriv ℝ (n + 1) T x = 0) :
      ∀ x ∈ U, iteratedFDeriv ℝ n T x = 0 := by
    intro x hx
    have h2x : (2 : ℝ) • x ∈ U := smul_ne_zero (by norm_num) hx
    have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ n T) U := fun y hy =>
      ((hsm y hy).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).differentiableWithinAt
    have hz : EqOn (fderiv ℝ (iteratedFDeriv ℝ n T)) 0 U := by
      intro y hy
      rw [fderiv_iteratedFDeriv, Function.comp_apply, hzero y hy]
      change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Point D) V) 0 = 0
      exact LinearIsometryEquiv.map_zero _
    have hconst := hU.is_const_of_fderiv_eq_zero hcon hd hz h2x hx
    ext v
    have hpow := pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num) (show 1 < n by omega)
    rw [pow_one] at hpow
    have H := hscale n x hx v
    rw [hconst] at H
    have H' := sub_eq_zero.mpr H
    rw [← sub_smul] at H'
    exact (smul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr hpow.ne')
  by_contra! h
  have hz : ∀ x ∈ U, iteratedFDeriv ℝ j T x = 0 := by
    intro x hx
    ext v
    simpa using h x hx v
  have haux (n : ℕ) : 2 ≤ n → (∀ x ∈ U, iteratedFDeriv ℝ n T x = 0) →
      ∀ x ∈ U, iteratedFDeriv ℝ 2 T x = 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hnz
      by_cases he : n + 1 = 2
      · rwa [he] at hnz
      · exact ih (by omega) (hdesc n (by omega) hnz)
  have hz2 := haux j hj hz
  have hd : DifferentiableOn ℝ (fderiv ℝ T) U :=
    fun x hx => ((hsm x hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp) |>.differentiableWithinAt
  have hzd : EqOn (fderiv ℝ (fderiv ℝ T)) 0 U := by
    intro x hx
    change fderiv ℝ (fderiv ℝ T) x = 0
    exact (ContinuousLinearMap.opNorm_zero_iff (fderiv ℝ (fderiv ℝ T) x)).mp (by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hz2 x hx, norm_zero])
  obtain ⟨A, hA⟩ := hU.exists_is_const_of_fderiv_eq_zero hcon hd hzd
  have hdT := hT.differentiableOn (by simp)
  obtain ⟨c, hc⟩ := hU.exists_eq_add_of_fderiv_eq hcon hdT A.differentiable.differentiableOn
    (fun x hx => (hA x hx).trans A.fderiv.symm)
  apply hnon A
  funext x
  by_cases hx : x = 0
  · subst x
    simpa using (hhom 0 le_rfl (0 : Point D))
  · have h2x : (2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx
    have hcx := hc hx
    have hc₂ := hc h2x
    change T x = A x + c at hcx
    change T ((2 : ℝ) • x) = A ((2 : ℝ) • x) + c at hc₂
    rw [hhom 2 (by norm_num), map_smul, hcx, smul_add, two_smul ℝ c,
      add_left_cancel_iff, add_eq_right] at hc₂
    simpa [hc₂] using hcx

end BoundaryLayers.SpacesNoKink
