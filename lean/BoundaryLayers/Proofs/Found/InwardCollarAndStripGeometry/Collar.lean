/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-! Normal coordinates for the fixed-width strips of SLN L2214–2220.
The normal and the defining function use the convention of AKMP L515–521. -/

open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology ENNReal

noncomputable section

namespace BoundaryLayers

private def augmentedCollar {d : ℕ} (n : Point d → Point d) (f : Point d → ℝ)
    (yt : Point d × ℝ) : Point d × ℝ :=
  (collarPoint n yt.1 yt.2, f yt.1)

private theorem augmentedCollar_smooth {d : ℕ} {n : Point d → Point d} {f : Point d → ℝ}
    {U : Set (Point d)} (hn : ContDiffOn ℝ ∞ n U) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (augmentedCollar n f) (U ×ˢ univ) := by
  have hfst : MapsTo Prod.fst (U ×ˢ (univ : Set ℝ)) U := fun _ h => h.1
  exact (contDiff_fst.contDiffOn.sub
    (contDiff_snd.contDiffOn.smul (hn.comp contDiff_fst.contDiffOn hfst))).prodMk
    (hf.comp_contDiffOn contDiff_fst.contDiffOn)

private theorem augmentedCollar_det_zero_depth {d : ℕ}
    (n : Point d → Point d) (f : Point d → ℝ) (y : Point d) (c : ℝ)
    (hn : DifferentiableAt ℝ n y) (hf : DifferentiableAt ℝ f y)
    (hu : ‖n y‖ = 1) (hc : 0 < c)
    (hdf : ∀ v, fderiv ℝ f y v = c * inner ℝ (n y) v) :
    (fderiv ℝ (augmentedCollar n f) (y, 0)).det ≠ 0 := by
  let L : Point d × ℝ →L[ℝ] Point d × ℝ :=
    (fst ℝ (Point d) ℝ - (snd ℝ (Point d) ℝ).smulRight (n y)).prod
      ((fderiv ℝ f y).comp (fst ℝ (Point d) ℝ))
  have hL : HasFDerivAt (augmentedCollar n f) L (y, 0) := by
    have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := (y, (0 : ℝ)))
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := (y, (0 : ℝ)))
    change HasFDerivAt (fun yt => (yt.1 - yt.2 • n yt.1, f yt.1)) L (y, 0)
    simpa only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply', zero_smul, zero_add, L] using
      (hfst.sub (hsnd.smul (hn.hasFDerivAt.comp (y, 0) hfst))).prodMk
        (hf.hasFDerivAt.comp (y, 0) hfst)
  rw [hL.fderiv]
  change LinearMap.det L.toLinearMap ≠ 0
  simp only [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  rintro ⟨v, t⟩ hv
  have h1 : v = t • n y := sub_eq_zero.mp (congrArg Prod.fst hv)
  have h2 : c * inner ℝ (n y) v = 0 := by
    have h := congrArg Prod.snd hv
    change fderiv ℝ f y v = 0 at h
    rwa [hdf] at h
  rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h2
  have ht : t = 0 := by simpa [hc.ne'] using h2
  simp [h1, ht]

private theorem augmentedCollar_invertible_near {d : ℕ} (Ω : Domain d)
    {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : ∀ y ∈ frontier Ω.interior, ‖Ω.normal y‖ = 1 ∧
      ∃ c > 0, ∀ v, fderiv ℝ f y v = c * inner ℝ (Ω.normal y) v) :
    ∃ V : Set (Point d × ℝ), IsOpen V ∧ (frontier Ω.interior ×ˢ {0}) ⊆ V ∧
      ContDiffOn ℝ ∞ (augmentedCollar Ω.normal f) V ∧
      ∀ yt ∈ V, (fderiv ℝ (augmentedCollar Ω.normal f) yt).det ≠ 0 := by
  obtain ⟨U, hUo, hU, hns⟩ := Ω.smoothNormal
  let W : Set (Point d × ℝ) := U ×ˢ univ
  have hWo : IsOpen W := hUo.prod isOpen_univ
  have hHs : ContDiffOn ℝ ∞ (augmentedCollar Ω.normal f) W :=
    augmentedCollar_smooth hns hf
  let detH := fun yt => (fderiv ℝ (augmentedCollar Ω.normal f) yt).det
  have hc : ContinuousOn detH W :=
    continuous_det.comp_continuousOn (hHs.continuousOn_fderiv_of_isOpen hWo (by simp))
  let V := W ∩ detH ⁻¹' {0}ᶜ
  refine ⟨V, hc.isOpen_inter_preimage hWo isClosed_singleton.isOpen_compl, ?_,
    hHs.mono inter_subset_left, fun _ h => h.2⟩
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  have ht' : t = 0 := ht
  subst t
  obtain ⟨hu, c, hc, hdf'⟩ := hdf y hy
  exact ⟨⟨hU hy, mem_univ _⟩, augmentedCollar_det_zero_depth _ _ y c
    ((hns.contDiffAt (hUo.mem_nhds (hU hy))).differentiableAt (by simp))
    (hf.differentiable (by simp) y) hu hc hdf'⟩

private theorem signed_collar_injective {d : ℕ} {B : Set (Point d)}
    (hB : IsCompact B) (n : Point d → Point d) (f : Point d → ℝ)
    (hu : ∀ y ∈ B, ‖n y‖ = 1) (hf : EqOn f 0 B)
    (hloc : ∀ y ∈ B, ∃ W, IsOpen W ∧ (y, (0 : ℝ)) ∈ W ∧
      InjOn (augmentedCollar n f) W) :
    ∃ ρ > 0, InjOn (fun yt : Point d × ℝ => collarPoint n yt.1 yt.2) (B ×ˢ Ioo (-ρ) ρ) := by
  by_contra! h
  let a := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hpair (k : ℕ) : ∃ l r : Point d × ℝ,
      l ∈ B ×ˢ Ioo (-a k) (a k) ∧ r ∈ B ×ˢ Ioo (-a k) (a k) ∧
      collarPoint n l.1 l.2 = collarPoint n r.1 r.2 ∧ l ≠ r := by
    have hk := h (a k) (ha k)
    simp only [InjOn, not_forall, exists_prop] at hk
    obtain ⟨x, hx, z, hz, he, hne⟩ := hk
    exact ⟨x, z, hx, hz, he, hne⟩
  choose l r hl hr he hn using hpair
  have ha₀ : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlt : Tendsto (fun k => (l k).2) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (abs_lt.mpr (hl k).2).le) ha₀
  have hrt : Tendsto (fun k => (r k).2) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (abs_lt.mpr (hr k).2).le) ha₀
  have hd (k : ℕ) : dist (l k).1 (r k).1 ≤ a k + a k := by
    have he' : (l k).1 - (r k).1 = (l k).2 • n (l k).1 - (r k).2 • n (r k).1 :=
      sub_eq_sub_iff_sub_eq_sub.mp (he k)
    rw [dist_eq_norm, he']
    calc
      _ ≤ ‖(l k).2 • n (l k).1‖ + ‖(r k).2 • n (r k).1‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, hu _ (hl k).1, hu _ (hr k).1, mul_one, mul_one]
        exact add_le_add (abs_lt.mpr (hl k).2).le (abs_lt.mpr (hr k).2).le
  have hdt : Tendsto (fun k => dist (l k).1 (r k).1) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hd (by simpa only [zero_add] using ha₀.add ha₀)
  obtain ⟨y, hy, ψ, hψ, hly⟩ := hB.tendsto_subseq (fun k => (hl k).1)
  have hry : Tendsto (fun k => (r (ψ k)).1) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero] at hly ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (by simpa only [zero_add] using (hdt.comp hψ.tendsto_atTop).add hly)
    simpa only [dist_comm (r (ψ k)).1 (l (ψ k)).1, Function.comp_apply] using
      dist_triangle (r (ψ k)).1 (l (ψ k)).1 y
  obtain ⟨W, hWo, hyW, hWinj⟩ := hloc y hy
  have hleft : Tendsto (l ∘ ψ) atTop (𝓝 (y, 0)) := hly.prodMk_nhds (hlt.comp hψ.tendsto_atTop)
  have hright : Tendsto (r ∘ ψ) atTop (𝓝 (y, 0)) := hry.prodMk_nhds (hrt.comp hψ.tendsto_atTop)
  obtain ⟨k, hkL, hkR⟩ := ((hleft.eventually (hWo.mem_nhds hyW)).and
    (hright.eventually (hWo.mem_nhds hyW))).exists
  apply hn (ψ k)
  exact hWinj hkL hkR (Prod.ext (he (ψ k))
    ((hf (hl (ψ k)).1).trans (hf (hr (ψ k)).1).symm))

/-- An inscribed ball touches the frontier in the inward normal direction. -/
private theorem interior_nearest_normal {d : ℕ} {D : Set (Point d)}
    (hD : IsOpen D) {n : Point d → Point d}
    (hn : ∀ y ∈ frontier D, ‖n y‖ = 1 ∧ D ⊆ halfSpace (n y) (inner ℝ y (n y)))
    {x : Point d} (hx : x ∈ D) (hDc : Dᶜ.Nonempty) :
    ∃ y ∈ frontier D, ∃ t > 0,
      x = collarPoint n y t ∧ infEDist x (frontier D) = ENNReal.ofReal t := by
  let t := infDist x Dᶜ
  have ht : 0 < t := (hD.isClosed_compl.notMem_iff_infDist_pos hDc).mp (by simpa using hx)
  obtain ⟨y, hy, hxy⟩ := hD.isClosed_compl.exists_infDist_eq_dist hDc x
  have hxy' : ‖x - y‖ = t := by rw [← dist_eq_norm, ← hxy]
  have hyB : y ∈ frontier D := by
    rw [← frontier_compl, hD.isClosed_compl.frontier_eq]
    refine ⟨hy, fun hInt => ?_⟩
    obtain ⟨b, hb, hbD⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
    let s : ℝ := min 1 (b / t) / 2
    have hs : 0 < s := div_pos (lt_min one_pos (div_pos hb ht)) (by norm_num)
    have hs1 : s < 1 := by
      have := min_le_left (1 : ℝ) (b / t)
      dsimp [s]
      linarith
    have hsb : s * t < b := by
      have hm := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (b / t)) ht.le
      rw [div_mul_cancel₀ _ ht.ne'] at hm
      dsimp [s]
      linarith
    let z := y + s • (x - y)
    have hz : z ∈ Dᶜ := hbD (show z ∈ ball y b from by
      rw [mem_ball, dist_eq_norm, show z - y = s • (x - y) by dsimp [z]; abel,
        norm_smul, Real.norm_of_nonneg hs.le, hxy']
      exact hsb)
    have hz' : dist x z = (1 - s) * t := by
      rw [dist_eq_norm, show x - z = (1 - s) • (x - y) by dsimp [z]; module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le), hxy']
    have hmin := infDist_le_dist_of_mem (x := x) hz
    change t ≤ dist x z at hmin
    rw [hz'] at hmin
    nlinarith [mul_pos hs ht]
  obtain ⟨hu, hsupport⟩ := hn y hyB
  have hsupport' : 0 < inner ℝ y (n y) - inner ℝ x (n y) := sub_pos.mpr (hsupport hx)
  have hdot : t ≤ inner ℝ y (n y) - inner ℝ x (n y) := by
    by_contra! h
    let u := (inner ℝ y (n y) - inner ℝ x (n y) + t) / 2
    have hu₀ : 0 < u := by dsimp [u]; linarith
    have huₜ : u < t := by dsimp [u]; linarith
    have hz : x + u • n y ∈ ball x t := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hu₀.le, hu, mul_one]
      exact huₜ
    have hside := hsupport (ball_infDist_compl_subset hz)
    change inner ℝ (x + u • n y) (n y) < inner ℝ y (n y) at hside
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at hside
    dsimp [u] at hside
    linarith
  have hdot' : inner ℝ (y - x) (n y) = t := by
    have hupper := real_inner_le_norm (y - x) (n y)
    rw [hu, mul_one, norm_sub_rev, hxy'] at hupper
    rw [← inner_sub_left] at hdot
    exact hupper.antisymm hdot
  have hnormal : y - x = t • n y := by
    have hsq : ‖y - x - t • n y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hdot', norm_sub_rev y x, hxy',
        norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
  refine ⟨y, hyB, t, ht, ?_, ?_⟩
  · change x = y - t • n y
    rw [← hnormal]
    abel
  · have hB : (frontier D).Nonempty := ⟨y, hyB⟩
    have hb1 : t ≤ infDist x (frontier D) :=
      infDist_le_infDist_of_subset
        (by simp [frontier, hD.interior_eq]) hB
    have hb2 : infDist x (frontier D) ≤ t := by
      simpa only [t, hxy] using infDist_le_dist_of_mem (x := x) hyB
    rw [← ENNReal.ofReal_toReal (infEDist_ne_top hB)]
    exact congrArg ENNReal.ofReal (hb2.antisymm hb1)

private theorem normal_line_deriv {d : ℕ} {f : Point d → ℝ}
    (hf : Differentiable ℝ f) (y ν : Point d) (t : ℝ) :
    deriv (fun s : ℝ => f (y - s • ν)) t = -fderiv ℝ f (y - t • ν) ν := by
  have hline : HasDerivAt (fun s : ℝ => y - s • ν) (-ν) t := by
    have h := (hasDerivAt_const t y).sub ((hasDerivAt_id' t).smul_const ν)
    change HasDerivAt (fun s : ℝ => y - s • ν) (0 - 1 • ν) t at h
    simpa only [one_smul, zero_sub] using h
  have h := (hf (y - t • ν)).hasFDerivAt.comp_hasDerivAt t hline
  change HasDerivAt (fun s : ℝ => f (y - s • ν)) (fderiv ℝ f (y - t • ν) (-ν)) t at h
  rw [h.deriv, map_neg]

private theorem normal_line_strictAnti {d : ℕ} {f : Point d → ℝ}
    (hf : Differentiable ℝ f) {y ν : Point d} {r : ℝ}
    (hs : ∀ t ∈ Ioo (-r) r, 0 < fderiv ℝ f (y - t • ν) ν) :
    StrictAntiOn (fun t : ℝ => f (y - t • ν)) (Ioo (-r) r) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (hf.continuous.comp (by fun_prop)).continuousOn
    fun t ht => ?_
  rw [normal_line_deriv hf]
  exact neg_neg_of_pos (hs t (interior_subset ht))

private theorem frontier_of_regular_zero {d : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) {y ν : Point d} (hy : f y = 0) (hv : 0 < fderiv ℝ f y ν) :
    y ∈ frontier {x | f x < 0} := by
  let D := {x | f x < (0 : ℝ)}
  have hDo : IsOpen D := isOpen_lt hf.continuous continuous_const
  rw [frontier, hDo.interior_eq]
  refine ⟨mem_closure_iff.mpr fun U hU hyU => ?_, by simp [D, hy]⟩
  have hline : Continuous (fun s : ℝ => y - s • ν) := by fun_prop
  have hs : Continuous (fun s : ℝ => fderiv ℝ f (y - s • ν) ν) :=
    ((hf.continuous_fderiv (by simp)).comp hline).clm_apply continuous_const
  have hboth : {s | 0 < fderiv ℝ f (y - s • ν) ν} ∩ (fun s : ℝ => y - s • ν) ⁻¹' U ∈ 𝓝 0 :=
    ((isOpen_lt continuous_const hs).inter (hU.preimage hline)).mem_nhds (by simpa using ⟨hv, hyU⟩)
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp hboth
  have hbI : ball (0 : ℝ) b = Ioo (-b) b := by rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  rw [hbI] at hbV
  have hdec := normal_line_strictAnti (hf.differentiable (by simp))
    (fun t ht => (hbV ht).1)
  have hb2 : b / 2 ∈ Ioo (-b) b := ⟨by linarith, by linarith⟩
  have hneg := hdec (show (0 : ℝ) ∈ Ioo (-b) b from ⟨by linarith, hb⟩)
    hb2 (by linarith : 0 < b / 2)
  refine ⟨y - (b / 2) • ν, (hbV hb2).2, ?_⟩
  change f (y - (b / 2) • ν) < 0
  simpa only [zero_smul, sub_zero, hy] using hneg


private theorem signed_inverse {d : ℕ} {D : Set (Point d)}
    {n : Point d → Point d} {f : Point d → ℝ} {r : ℝ}
    (hD : D = {x | f x < 0}) (hf : ContDiff ℝ ∞ f) (hzero : EqOn f 0 (frontier D))
    (hregular : ∀ y ∈ frontier D, 0 < fderiv ℝ f y (n y))
    {U : Set (Point d)} (hUo : IsOpen U) (hU : frontier D ⊆ U) (hn : ContinuousOn n U)
    (hlocal : ∀ yt ∈ frontier D ×ˢ Ioo (-r) r,
      ContDiffAt ℝ ∞ (augmentedCollar n f) yt ∧ (fderiv ℝ (augmentedCollar n f) yt).det ≠ 0)
    (hinj : InjOn (fun yt : Point d × ℝ => collarPoint n yt.1 yt.2)
      (frontier D ×ˢ Ioo (-r) r)) :
    let Φ := fun yt : Point d × ℝ => collarPoint n yt.1 yt.2
    let S := frontier D ×ˢ Ioo (-r) r
    let V := Φ '' S
    IsOpen V ∧ ∃ g : Point d → Point d × ℝ, ContDiffOn ℝ ∞ g V ∧
      LeftInvOn g Φ S ∧ RightInvOn g Φ V ∧ MapsTo g V S := by
  intro Φ S V
  let H := augmentedCollar n f
  let g := Function.invFunOn Φ S
  have hin : SurjOn Φ S V := surjOn_image Φ S
  have hRegOpen : IsOpen (U ∩ {y | 0 < fderiv ℝ f y (n y)}) := by
    have hSlope : ContinuousOn (fun y => fderiv ℝ f y (n y)) U :=
      (hf.continuous_fderiv (by simp)).continuousOn.clm_apply hn
    exact hSlope.isOpen_inter_preimage hUo isOpen_Ioi
  have hloc (x : Point d) (hx : x ∈ V) : V ∈ 𝓝 x ∧ ContDiffAt ℝ ∞ g x := by
    obtain ⟨yt, hyt, hxt⟩ := hx
    have hH : H yt = (x, 0) := Prod.ext hxt (hzero hyt.1)
    obtain ⟨hs, hd⟩ := hlocal yt hyt
    let e' := (fderiv ℝ H yt).toContinuousLinearEquivOfDetNeZero hd
    have he' : HasFDerivAt H (e' : _ →L[ℝ] _) yt := by
      simpa only [e', coe_toContinuousLinearEquivOfDetNeZero] using
        (hs.differentiableAt (by simp)).hasFDerivAt
    let e := hs.toOpenPartialHomeomorph H he' (by simp)
    let j : Point d → Point d × ℝ := fun z => e.symm (z, 0)
    have hmem : (x, 0) ∈ e.target := hH ▸ hs.image_mem_toOpenPartialHomeomorph_target he' (by simp)
    have hjs : ContDiffAt ℝ ∞ j x := by
      have hsm := hs.to_localInverse he' (by simp)
      change ContDiffAt ℝ ∞ e.symm (H yt) at hsm
      rw [hH] at hsm
      exact hsm.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hjx : j x = yt := by
      change e.symm (x, 0) = yt
      rw [← hH]
      exact e.left_inv (hs.mem_toOpenPartialHomeomorph_source he' (by simp))
    let P := (U ∩ {y | 0 < fderiv ℝ f y (n y)}) ×ˢ Ioo (-r) r
    have hjxP : j x ∈ P := by
      rw [hjx]
      exact ⟨⟨hU hyt.1, hregular _ hyt.1⟩, hyt.2⟩
    have hjP : ∀ᶠ z in 𝓝 x, j z ∈ P :=
      hjs.continuousAt.eventually ((hRegOpen.prod isOpen_Ioo).mem_nhds hjxP)
    have htar : ∀ᶠ z in 𝓝 x, (z, (0 : ℝ)) ∈ e.target :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (e.open_target.mem_nhds hmem)
    have hj : ∀ᶠ z in 𝓝 x, j z ∈ S ∧ Φ (j z) = z := by
      filter_upwards [hjP, htar] with z hzP hz
      have hright : H (j z) = (z, 0) := e.right_inv hz
      have hlevel : f (j z).1 = 0 := congrArg Prod.snd hright
      have hjB : (j z).1 ∈ frontier D := by
        rw [hD]
        exact frontier_of_regular_zero hf hlevel hzP.1.2
      exact ⟨⟨hjB, hzP.2⟩, congrArg Prod.fst hright⟩
    refine ⟨hj.mono fun z hz => ⟨j z, hz.1, hz.2⟩, hjs.congr_of_eventuallyEq ?_⟩
    filter_upwards [hj] with z hz
    have heq : g (Φ (j z)) = j z := hinj.leftInvOn_invFunOn hz.1
    rwa [hz.2] at heq
  exact ⟨isOpen_iff_mem_nhds.mpr fun x hx => (hloc x hx).1,
    g, fun x hx => (hloc x hx).2.contDiffWithinAt, hinj.leftInvOn_invFunOn,
    hin.rightInvOn_invFunOn, hin.mapsTo_invFunOn⟩

/-- Signed normal coordinates on an open neighborhood of the reference boundary. The real
coordinate is positive on the domain side. -/
public theorem reference_signed_collar {d : ℕ} (Ω : Domain d) :
    ∃ r > 0, r ≤ 1 ∧
      let Φ := fun yt : Point d × ℝ => collarPoint Ω.normal yt.1 yt.2
      let S := frontier Ω.interior ×ˢ Ioo (-r) r
      let V := Φ '' S
      IsOpen V ∧ ∃ g : Point d → Point d × ℝ, ContDiffOn ℝ ∞ g V ∧
        LeftInvOn g Φ S ∧ RightInvOn g Φ V ∧ MapsTo g V S ∧
        ∀ yt ∈ S, Φ yt ∈ Ω.interior ↔ 0 < yt.2 := by
  obtain ⟨f, hf, hDf, hdf⟩ := Ω.definingFunction
  let B := frontier Ω.interior
  have hB : IsCompact B :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (Ω.bounded.closure.subset frontier_subset_closure)
  obtain ⟨V, hV, hBV, hHs, hdet⟩ := augmentedCollar_invertible_near Ω hf (fun y hy =>
    ⟨(hdf y hy).2.1, (hdf y hy).2.2⟩)
  have hloc (yt : Point d × ℝ) (hyt : yt ∈ V) :=
    hHs.contDiffAt (hV.mem_nhds hyt)
  have hzero : EqOn f 0 B := fun y hy => (hdf y hy).1
  have hunit (y : Point d) (hy : y ∈ B) : ‖Ω.normal y‖ = 1 := (hdf y hy).2.1
  have hregular (y : Point d) (hy : y ∈ B) : 0 < fderiv ℝ f y (Ω.normal y) := by
    obtain ⟨c, hc, hc'⟩ := (hdf y hy).2.2
    rw [hc', real_inner_self_eq_norm_sq, hunit y hy, one_pow, mul_one]
    exact hc
  obtain ⟨R, hR, hRinj⟩ := signed_collar_injective hB Ω.normal f hunit hzero (by
    intro y hy
    have hyV := hBV (show (y, (0 : ℝ)) ∈ B ×ˢ {0} from ⟨hy, rfl⟩)
    let e' := (fderiv ℝ (augmentedCollar Ω.normal f) (y, 0)).toContinuousLinearEquivOfDetNeZero
      (hdet (y, 0) hyV)
    have he' : HasFDerivAt (augmentedCollar Ω.normal f) (e' : _ →L[ℝ] _) (y, 0) := by
      simpa only [e', coe_toContinuousLinearEquivOfDetNeZero] using
        ((hloc (y, 0) hyV).differentiableAt (by simp)).hasFDerivAt
    let e := (hloc (y, 0) hyV).toOpenPartialHomeomorph _ he' (by simp)
    exact ⟨e.source, e.open_source,
      (hloc (y, 0) hyV).mem_toOpenPartialHomeomorph_source he' (by simp), e.injOn⟩)
  obtain ⟨U, hUo, hBU, hn⟩ := Ω.smoothNormal
  let W : Set (Point d × ℝ) := U ×ˢ univ
  let Φ := fun yt : Point d × ℝ => collarPoint Ω.normal yt.1 yt.2
  let slope := fun yt : Point d × ℝ => fderiv ℝ f (Φ yt) (Ω.normal yt.1)
  have hnf : ContinuousOn (Ω.normal ∘ Prod.fst) W :=
    hn.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hΦ : ContinuousOn Φ W :=
    continuous_fst.continuousOn.sub (continuous_snd.continuousOn.smul hnf)
  have hSlope : ContinuousOn slope W :=
    ((hf.continuous_fderiv (by simp)).comp_continuousOn hΦ).clm_apply hnf
  let W' := V ∩ (W ∩ slope ⁻¹' Ioi 0)
  have hWo : IsOpen W' := hV.inter (hSlope.isOpen_inter_preimage (hUo.prod isOpen_univ) isOpen_Ioi)
  have hW' : B ×ˢ {0} ⊆ W' := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have ht' : t = 0 := ht
    subst t
    have hpos : 0 < slope (y, 0) := by simpa [slope, Φ, collarPoint] using hregular y hy
    exact ⟨hBV ⟨hy, rfl⟩, ⟨⟨hBU hy, mem_univ _⟩, hpos⟩⟩
  obtain ⟨δ, hδ, hδW⟩ := (hB.prod isCompact_singleton).exists_cthickening_subset_open hWo hW'
  let r := min 1 (min R δ)
  have hr : 0 < r := lt_min one_pos (lt_min hR hδ)
  have hrR : r ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  let S := B ×ˢ Ioo (-r) r
  have hS (yt : Point d × ℝ) (hyt : yt ∈ S) : yt ∈ W' := by
    refine hδW (mem_cthickening_of_dist_le yt (yt.1, 0) δ _ ⟨hyt.1, rfl⟩ ?_)
    simpa [Prod.dist_eq, Real.dist_eq] using (abs_lt.mpr hyt.2).le.trans hrδ
  have hinj : InjOn Φ S := hRinj.mono (prod_mono_right (Ioo_subset_Ioo (neg_le_neg hrR) hrR))
  obtain ⟨hopen, g, hgs, hleft, hright, hmaps⟩ :=
    signed_inverse hDf hf hzero hregular hUo hBU hn.continuousOn
      (fun yt hyt => ⟨hloc yt (hS yt hyt).1, hdet yt (hS yt hyt).1⟩) hinj
  refine ⟨r, hr, min_le_left _ _, hopen, g, hgs, hleft, hright, hmaps, ?_⟩
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  have hdec := normal_line_strictAnti (y := y) (ν := Ω.normal y) (hf.differentiable (by simp))
    (fun t ht => (hS (y, t) ⟨hy, ht⟩).2.2)
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hf0 : f (y - (0 : ℝ) • Ω.normal y) = 0 := by simpa using hzero hy
  rw [hDf]
  change f (y - t • Ω.normal y) < 0 ↔ 0 < t
  constructor
  · intro h
    by_contra! ht'
    have hle := hdec.antitoneOn ht h0 ht'
    rw [hf0] at hle
    linarith
  · intro h
    simpa only [hf0] using hdec h0 ht h


/-- The normal coordinate in an inward strip equals the distance to the frontier. -/
public theorem inward_collar_image {d : ℕ} {D : Set (Point d)} {n : Point d → Point d}
    (hD : IsOpen D)
    (hn : ∀ y ∈ frontier D, ‖n y‖ = 1 ∧ D ⊆ halfSpace (n y) (inner ℝ y (n y)))
    {r a : ℝ} (har : a ≤ r)
    (hinj : InjOn (fun yt : Point d × ℝ => collarPoint n yt.1 yt.2)
      (frontier D ×ˢ Ioo (0 : ℝ) r))
    (hinto : MapsTo (fun yt : Point d × ℝ => collarPoint n yt.1 yt.2)
      (frontier D ×ˢ Ioo (0 : ℝ) r) D) :
    let Φ := fun yt : Point d × ℝ => collarPoint n yt.1 yt.2
    let S := frontier D ×ˢ Ioo (0 : ℝ) a
    Φ '' S = boundaryStrip D a ∧
      ∀ yt ∈ S, infEDist (Φ yt) (frontier D) = ENNReal.ofReal yt.2 := by
  intro Φ S
  have hfront : frontier D ⊆ Dᶜ := by simp [frontier, hD.interior_eq]
  have hS : S ⊆ frontier D ×ˢ Ioo (0 : ℝ) r := prod_mono_right (Ioo_subset_Ioo_right har)
  have hdepth (yt : Point d × ℝ) (hyt : yt ∈ S) :
      infEDist (Φ yt) (frontier D) = ENNReal.ofReal yt.2 := by
    obtain ⟨y, hy, t, ht, heq, hdist⟩ :=
      interior_nearest_normal hD hn (hinto (hS hyt)) ⟨yt.1, hfront hyt.1⟩
    have hle := infEDist_le_edist_of_mem (x := Φ yt) hyt.1
    rw [hdist, edist_dist, dist_eq_norm] at hle
    have hsub : Φ yt - yt.1 = -(yt.2 • n yt.1) := by dsimp [Φ, collarPoint]; abel
    have ht' : t ≤ yt.2 := by
      rw [hsub, norm_neg, norm_smul, (hn _ hyt.1).1, mul_one,
        Real.norm_of_nonneg hyt.2.1.le] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hyt.2.1.le).mp hle
    have hp : (y, t) ∈ frontier D ×ˢ Ioo (0 : ℝ) r :=
      ⟨hy, ht, ht'.trans_lt ((hS hyt).2.2)⟩
    have hsnd : yt.2 = t := congrArg Prod.snd (hinj (hS hyt) hp heq)
    rw [hdist, hsnd]
  refine ⟨Subset.antisymm ?_ ?_, hdepth⟩
  · rintro _ ⟨yt, hyt, rfl⟩
    exact ⟨hinto (hS hyt), by rw [hdepth yt hyt]; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hyt.2.1.le |>.mpr hyt.2.2⟩
  · intro x hx
    obtain ⟨p, hp, _⟩ := infEDist_lt_iff.mp hx.2
    obtain ⟨y, hy, t, ht, heq, hdist⟩ := interior_nearest_normal hD hn hx.1 ⟨p, hfront hp⟩
    have hta : ENNReal.ofReal t < ENNReal.ofReal a := hdist ▸ hx.2
    exact ⟨(y, t), ⟨hy, ht, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hta⟩, heq.symm⟩

end BoundaryLayers
