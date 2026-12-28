/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The derivative jumps in dimension one in the proof of the regularity theorem. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace BoundaryLayers
namespace SpacesBesov

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem radial_derivative {b : ℕ → ℝ} {B : ℝ × Point 1 → V}
    (hB : ConeProfile b B) (u : Point 1) (hu : ‖u‖ = 1) :
    ∃ q : ℝ → V, (∀ r > 0, HasDerivAt (fun r => r • B (r, u)) (q r) r) ∧
      ‖q 0‖ ≤ b 0 ∧ (∀ r ≥ 0, ‖q r‖ ≤ b 0 + b 1) ∧
      ∀ r s, 0 ≤ r → 0 ≤ s → ‖q r - q s‖ ≤ (2 * b 1 + b 2) * |r - s| := by
  let P : ℝ → V := fun r => B (r, u)
  have hpdom r (hr : 0 < r) : (r, u) ∈ polarDomain (Point 1) := by
    refine ⟨hr, ?_⟩
    change 1 / 2 < ‖u‖ ∧ ‖u‖ < 2
    rw [hu]
    norm_num
  have hb := Cone.profile_nonneg_of_dim (D := 1) le_rfl hB
  have hP : ContDiffOn ℝ ∞ P (Ioi 0) :=
    hB.1.comp (contDiffOn_id.prodMk contDiffOn_const) hpdom
  have hPd (r) (hr : 0 < r) : DifferentiableAt ℝ P r :=
    (hP.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)
  have hPdd (r) (hr : 0 < r) : DifferentiableAt ℝ (deriv P) r :=
    ((hP.deriv_of_isOpen (m := 1) isOpen_Ioi (by simp)).contDiffAt
      (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)
  have hbound j r (hr : 0 < r) : ‖iteratedDeriv j P r‖ ≤ b j := by
    let L := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Point 1)
    let B' := fun z : ℝ × Point 1 => B (z + (0, u))
    let s := (fun z : ℝ × Point 1 => z + (0, u)) ⁻¹' polarDomain (Point 1)
    have hs : IsOpen s := Cone.isOpen_polarDomain.preimage (continuous_id.add continuous_const)
    have hB' : ContDiffOn ℝ ∞ B' s :=
      hB.1.comp (contDiffOn_id.add contDiffOn_const) (mapsTo_preimage _ _)
    have hrL : L r ∈ s := by
      change (r, (0 : Point 1)) + (0, u) ∈ polarDomain (Point 1)
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using hpdom r hr
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simp [L, Prod.norm_def]
    have hcomp := Cone.norm_comp_linear L hs hB' hrL j
    have he : B' ∘ L = P := by
      funext x
      change B ((x, (0 : Point 1)) + (0, u)) = B (x, u)
      simp
    rw [he, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedFDeriv_comp_add_right] at hcomp
    have hLr : L r + (0, u) = (r, u) := by
      change (r, (0 : Point 1)) + (0, u) = (r, u)
      simp
    rw [hLr] at hcomp
    exact hcomp.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
      (hB.2.1 j _ (hpdom r hr)))
  have h0 r (hr : 0 < r) : ‖P r‖ ≤ b 0 := by simpa using hbound 0 r hr
  have h1 r (hr : 0 < r) : ‖deriv P r‖ ≤ b 1 := by simpa using hbound 1 r hr
  have h2 r (hr : 0 < r) : ‖deriv (deriv P) r‖ ≤ b 2 := by
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] using hbound 2 r hr
  have hzero r (hr : 1 < r) : P =ᶠ[𝓝 r] 0 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact hB.2.2 _ (hpdom x (one_pos.trans hx)) hx.le
  have hpLip : LipschitzOnWith (Real.toNNReal (b 1)) P (Ioi 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (hb 1), dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le hPd h1 (convex_Ioi _) hy hx
  have hCauchy : Cauchy (𝓝[>] (0 : ℝ)) := (cauchy_nhds : Cauchy (𝓝 (0 : ℝ))).mono nhdsWithin_le_nhds
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp
    (hCauchy.map_of_le hpLip.uniformContinuousOn inf_le_right)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hvb : ‖v‖ ≤ b 0 := le_of_tendsto hv.norm (hpos.mono fun r hr => h0 r hr)
  let Q := fun r : ℝ => r • deriv P r + P r
  have hQ r (hr : 0 < r) : HasDerivAt (fun r => r • P r) (Q r) r := by
    simpa only [Q, id_eq, one_smul] using (hasDerivAt_id r).fun_smul (hPd r hr).hasDerivAt
  have hQd r (hr : 0 < r) :
      HasDerivAt Q (r • deriv (deriv P) r + (deriv P r + deriv P r)) r := by
    simpa only [Q, id_eq, one_smul, add_assoc] using
      ((hasDerivAt_id r).fun_smul (hPdd r hr).hasDerivAt).fun_add (hPd r hr).hasDerivAt
  have hQbound r (hr : 0 < r) : ‖Q r‖ ≤ b 0 + b 1 := by
    by_cases h : r ≤ 1
    · calc
        _ ≤ ‖r • deriv P r‖ + ‖P r‖ := norm_add_le _ _
        _ ≤ b 1 + b 0 := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h).trans (h1 r hr)) (h0 r hr)
        _ = _ := add_comm _ _
    · have H := hzero r (lt_of_not_ge h)
      simpa [Q, H.eq_of_nhds, H.deriv_eq] using add_nonneg (hb 0) (hb 1)
  have hQderiv r (hr : 0 < r) : ‖deriv Q r‖ ≤ 2 * b 1 + b 2 := by
    rw [(hQd r hr).deriv]
    by_cases h : r ≤ 1
    · calc
        _ ≤ ‖r • deriv (deriv P) r‖ + (‖deriv P r‖ + ‖deriv P r‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ b 2 + (b 1 + b 1) := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h).trans (h2 r hr))
            (add_le_add (h1 r hr) (h1 r hr))
        _ = _ := by ring
    · have H := hzero r (lt_of_not_ge h)
      have H' : deriv P =ᶠ[𝓝 r] deriv (0 : ℝ → V) := H.deriv
      simpa [H.deriv_eq, H'.deriv_eq] using (show 0 ≤ 2 * b 1 + b 2 by linarith [hb 1, hb 2])
  have hQlim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    have hlim : Tendsto (fun r : ℝ => r • deriv P r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r : ℝ => r * b 1) ?_ ?_
      · filter_upwards [hpos] with r hr
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_mul_of_nonneg_left (h1 r hr) hr.le
      · simpa only [zero_mul, id_eq] using (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const (b 1)
    simpa only [Q, zero_add] using hlim.add hv
  let q r := if r = 0 then v else Q r
  have hLip (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
      ‖Q r - Q s‖ ≤ (2 * b 1 + b 2) * |r - s| := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun r hr => (hQd r hr).differentiableAt) hQderiv (convex_Ioi _) hs hr
  have hLip0 (r : ℝ) (hr : 0 < r) : ‖Q r - v‖ ≤ (2 * b 1 + b 2) * |r - 0| := by
    have hleft := (tendsto_const_nhds (x := Q r)).sub hQlim |>.norm
    have hrght : Tendsto (fun s : ℝ => (2 * b 1 + b 2) * |r - s|)
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 * b 1 + b 2) * |r - 0|)) :=
      ((by fun_prop : Continuous (fun s : ℝ => (2 * b 1 + b 2) * |r - s|)).continuousAt).continuousWithinAt
    exact le_of_tendsto_of_tendsto hleft hrght (hpos.mono fun s hs => hLip r s hr hs)
  refine ⟨q, fun r hr => by simpa only [q, ite_eq_right hr.ne'] using hQ r hr,
    by simpa [q] using hvb, ?_, ?_⟩
  · intro r hr
    rcases hr.eq_or_lt with he | hr
    · simpa only [← he, q, ite_eq_left rfl] using hvb.trans (le_add_of_nonneg_right (hb 1))
    · simpa only [q, ite_eq_right hr.ne'] using hQbound r hr
  · intro r s hr hs
    rcases hr.eq_or_lt with hzr | hr <;> rcases hs.eq_or_lt with hzs | hs
    · simp [← hzr, ← hzs]
    · subst r
      rw [norm_sub_rev, abs_sub_comm]
      simpa only [q, ite_eq_left rfl, ite_eq_right hs.ne'] using hLip0 s hs
    · subst s
      simpa only [q, ite_eq_left rfl, ite_eq_right hr.ne'] using hLip0 r hr
    · simpa only [q, ite_eq_right hr.ne', ite_eq_right hs.ne'] using hLip r s hr hs

private noncomputable def coordinateLine : ℝ →L[ℝ] Point 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (basis 0)

private theorem coordinateLine_apply (t : ℝ) : coordinateLine t = t • basis 0 := rfl

private theorem norm_coordinateLine_le : ‖coordinateLine‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro t
  rw [coordinateLine_apply, norm_smul]
  simp [basis]

private theorem coordinateLine_coord (a : Point 1) : coordinateLine (a 0) = a := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [coordinateLine_apply, basis]

omit [CompleteSpace V] in
private theorem cone_ray {B : ℝ × Point 1 → V} (a u : Point 1) (hu : ‖u‖ = 1)
    (r : ℝ) (hr : 0 < r) : cone a B (a + r • u) = r • B (r, u) := by
  rw [cone, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem intervalIntegrable_bounded {f : ℝ → V} {N : ℝ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ x, ‖f x‖ ≤ N) (s t : ℝ) :
    IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  have hh : IntegrableOn (fun _ : ℝ => N) (Ι s t) volume :=
    intervalIntegrable_iff.mp intervalIntegrable_const
  exact hh.mono' hf.restrict (Eventually.of_forall hb)

private theorem cone_jump {b : ℕ → ℝ} {B : ℝ × Point 1 → V} (hB : ConeProfile b B)
    (a : Point 1) :
    ∃ (G : ℝ → V) (w : V), (∀ s t, ‖G s - G t‖ ≤ (2 * b 1 + b 2) * |s - t|) ∧
      ‖w‖ ≤ 2 * b 0 ∧ (∀ t, ‖G t‖ ≤ 3 * b 0 + b 1) ∧
      ∀ s t, cone a B (coordinateLine t) - cone a B (coordinateLine s) =
        ∫ τ in s..t, (G τ + if a 0 < τ then w else 0) := by
  let e := basis (d := 1) 0
  have he : ‖e‖ = 1 := by simp [e, basis]
  obtain ⟨p, hp, hp0, hpb, hpl⟩ := radial_derivative hB e he
  obtain ⟨m, hm, hm0, hmb, hml⟩ := radial_derivative hB (-e) (by simpa only [norm_neg] using he)
  let z := a 0
  let w := p 0 + m 0
  let G := fun t : ℝ => if z < t then p (t - z) - w else -m (z - t)
  have hw : ‖w‖ ≤ 2 * b 0 := (norm_add_le _ _).trans (by linarith)
  have hb := Cone.profile_nonneg_of_dim (D := 1) le_rfl hB
  have hG₀ : G z = -m 0 := by simp [G]
  have hleft s t (hs : s ≤ z) (ht : t ≤ z) :
      ‖G s - G t‖ ≤ (2 * b 1 + b 2) * |s - t| := by
    simp only [G, ite_eq_right (not_lt_of_ge hs), ite_eq_right (not_lt_of_ge ht), neg_sub_neg,
      norm_sub_rev]
    simpa only [show z - s - (z - t) = t - s by ring, abs_sub_comm t s] using
      hml (z - s) (z - t) (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
  have hright s t (hs : z ≤ s) (ht : z ≤ t) :
      ‖G s - G t‖ ≤ (2 * b 1 + b 2) * |s - t| := by
    have hEq x (hx : z ≤ x) : G x = p (x - z) - w := by
      rcases hx.eq_or_lt with rfl | hx
      · rw [hG₀, sub_self]
        dsimp only [w]
        abel
      · exact ite_eq_left hx
    rw [hEq s hs, hEq t ht, sub_sub_sub_cancel_right]
    simpa only [sub_sub_sub_cancel_right] using
      hpl (s - z) (t - z) (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
  have hcross s t (hs : s ≤ z) (ht : z ≤ t) :
      ‖G s - G t‖ ≤ (2 * b 1 + b 2) * |s - t| := by
    rw [← sub_add_sub_cancel (G s) (G z) (G t)]
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (2 * b 1 + b 2) * |s - z| + (2 * b 1 + b 2) * |z - t| :=
        add_le_add (hleft s z hs le_rfl) (hright z t le_rfl ht)
      _ = _ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr ht),
          abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
        ring
  have hG s t : ‖G s - G t‖ ≤ (2 * b 1 + b 2) * |s - t| := by
    rcases le_total s z with hs | hs <;> rcases le_total t z with ht | ht
    · exact hleft _ _ hs ht
    · exact hcross _ _ hs ht
    · rw [norm_sub_rev, abs_sub_comm]
      exact hcross _ _ ht hs
    · exact hright _ _ hs ht
  have hGnorm t : ‖G t‖ ≤ 3 * b 0 + b 1 := by
    rcases le_or_gt t z with ht | ht
    · simp only [G, ite_eq_right (not_lt_of_ge ht), norm_neg]
      linarith [hmb (z - t) (sub_nonneg.mpr ht), hb 0]
    · simp only [G, ite_eq_left ht]
      exact (norm_sub_le _ _).trans (by linarith [hpb (t - z) (sub_nonneg.mpr ht.le)])
  let g := fun t => G t + if z < t then w else 0
  have hgleft t (ht : t ≤ z) : g t = -m (z - t) := by
    simp only [g, G, ite_eq_right (not_lt_of_ge ht), add_zero]
  have hgright t (ht : z < t) : g t = p (t - z) := by
    simp only [g, G, ite_eq_left ht, sub_add_cancel]
  have hgnorm t : ‖g t‖ ≤ b 0 + b 1 := by
    rcases le_or_gt t z with ht | ht
    · rw [hgleft t ht, norm_neg]
      exact hmb _ (sub_nonneg.mpr ht)
    · rw [hgright t ht]
      exact hpb _ (sub_nonneg.mpr ht.le)
  have hGc : Continuous G :=
    (LipschitzWith.of_dist_le' (K := 2 * b 1 + b 2) fun x y => by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hG x y).continuous
  have hgm : AEStronglyMeasurable g volume := hGc.aestronglyMeasurable.add
    (aestronglyMeasurable_const.indicator (s := Ioi z) measurableSet_Ioi)
  have hgi := intervalIntegrable_bounded hgm hgnorm
  let f := fun t => cone a B (coordinateLine t)
  obtain ⟨K, _, HK⟩ := RegConeDerivatives.proof 1 0 le_rfl
  have hfc : Continuous f :=
    (LipschitzWith.of_dist_le' (f := cone a B) (K := K * (b 0 + b 1)) fun x y => by
      simpa only [dist_eq_norm] using (HK V a b B hB).2.2 x y).continuous.comp coordinateLine.continuous
  have hfleft t (ht : t < z) : HasDerivAt f (g t) t := by
    rw [hgleft t ht.le]
    have hd := (hm (z - t) (sub_pos.mpr ht)).scomp t ((hasDerivAt_id t).const_sub z)
    have hder : HasDerivAt (fun x : ℝ => (z - x) • B (z - x, -e)) (-m (z - t)) t := by
      simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using hd
    apply hder.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with x hx
    have hline : coordinateLine x = a + (z - x) • (-e) := by
      rw [← coordinateLine_coord a, show (z - x) • (-e) = coordinateLine (x - z) by
        rw [coordinateLine_apply, smul_neg, ← neg_smul, neg_sub], ← map_add]
      congr 1
      dsimp only [z]
      ring
    change cone a B (coordinateLine x) = _
    rw [hline, cone_ray a (-e) (by simpa using he) _ (sub_pos.mpr hx)]
  have hfright t (ht : z < t) : HasDerivAt f (g t) t := by
    rw [hgright t ht]
    have hd := (hp (t - z) (sub_pos.mpr ht)).scomp t ((hasDerivAt_id t).sub_const z)
    have hder : HasDerivAt (fun x : ℝ => (x - z) • B (x - z, e)) (p (t - z)) t := by
      simpa only [Function.comp_def, id_eq, one_smul] using hd
    apply hder.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hline : coordinateLine x = a + (x - z) • e := by
      change coordinateLine x = a + coordinateLine (x - z)
      rw [← coordinateLine_coord a, ← map_add]
      congr 1
      dsimp only [z]
      ring
    change cone a B (coordinateLine x) = _
    rw [hline, cone_ray a e he _ (sub_pos.mpr hx)]
  have hordered s t (hst : s ≤ t) : ∫ τ in s..t, g τ = f t - f s := by
    rcases le_or_gt t z with ht | ht
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hfc.continuousOn
        (fun x hx => hfleft x (hx.2.trans_le ht)) (hgi s t)
    rcases le_or_gt z s with hs | hs
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hfc.continuousOn
        (fun x hx => hfright x (hs.trans_lt hx.1)) (hgi s t)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgi s z) (hgi z t),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hfc.continuousOn
        (fun x hx => hfleft x hx.2) (hgi s z),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hfc.continuousOn
        (fun x hx => hfright x hx.1) (hgi z t)]
    abel
  refine ⟨G, w, hG, hw, hGnorm, fun s t => ?_⟩
  rcases le_total s t with hst | hts
  · exact (hordered s t hst).symm
  · change f t - f s = ∫ τ in s..t, g τ
    rw [intervalIntegral.integral_symm, hordered t s hts, neg_sub]

end SpacesBesov

open SpacesBesov in
public theorem RegSpaceJumps.proof : RegSpaceJumps.Stmt := by
  intro L
  refine ⟨3, by norm_num, ?_⟩
  intro ι V _ _ _ _ c a b F₀ B F hF
  choose G w hGl hw hGb hFTC using fun i => cone_jump (hF.profile i) (a i)
  have hb i := Cone.profile_nonneg_of_dim (D := 1) le_rfl (hF.profile i)
  have hc j : 0 ≤ c j := (norm_nonneg _).trans (hF.bound j 0)
  let M i := 2 * b i 1 + b i 2
  let R i := 5 * b i 0 + b i 1
  have hMs : Summable M := ((hF.summable 1).mul_left 2).add (hF.summable 2)
  have hRs : Summable R := ((hF.summable 0).mul_left 5).add (hF.summable 1)
  have hws : Summable (fun i => ‖w i‖) :=
    (hF.summable 0).mul_left 2 |>.of_nonneg_of_le (fun i => norm_nonneg _) hw
  let g i t := if a i 0 < t then w i else 0
  have hgb i t : ‖g i t‖ ≤ ‖w i‖ := by
    dsimp only [g]
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hGs t : Summable (fun i => G i t) :=
    (((hF.summable 0).mul_left 3).add (hF.summable 1)).of_norm_bounded (fun i => hGb i t)
  have hgs t : Summable (fun i => g i t) := hws.of_norm_bounded (fun i => hgb i t)
  let f₀ := F₀ ∘ coordinateLine
  let G₀ := deriv f₀
  have hf₀ : ContDiff ℝ ∞ f₀ := hF.smooth.comp coordinateLine.contDiff
  have hG₀c : Continuous G₀ :=
    continuousOn_univ.mp
      (hf₀.contDiffOn.deriv_of_isOpen (m := 1) isOpen_univ (by simp)).continuousOn
  have hG₀d t : DifferentiableAt ℝ G₀ t :=
    ((hf₀.contDiffOn.deriv_of_isOpen (m := 1) isOpen_univ (by simp)).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ t))).differentiableAt (by simp)
  have hG₀b t : ‖deriv G₀ t‖ ≤ c 2 := by
    have hh := Cone.norm_comp_linear coordinateLine isOpen_univ hF.smooth.contDiffOn
      (mem_univ (coordinateLine t)) 2
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) norm_coordinateLine_le)).trans (hF.bound 2 _))
  have hG₀l s t : ‖G₀ s - G₀ t‖ ≤ c 2 * |s - t| := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hG₀d t)
      (fun t _ => hG₀b t) convex_univ (mem_univ t) (mem_univ s)
  refine ⟨fun t => G₀ t + ∑' i, G i t, w, ?_, hws, ?_, ?_⟩
  · intro s t
    have hdiff := ((hGs s).hasSum.sub (hGs t).hasSum).norm_le_of_bounded
      (hMs.hasSum.mul_right |s - t|) (fun i => hGl i s t)
    have hMle : ∑' i, M i ≤ 2 * c 1 + c 2 := by
      dsimp only [M]
      rw [((hF.summable 1).mul_left 2).tsum_add (hF.summable 2), tsum_mul_left]
      linarith [hF.sum_le 1, hF.sum_le 2]
    change ‖G₀ s + (∑' i, G i s) - (G₀ t + ∑' i, G i t)‖ ≤ _
    rw [show G₀ s + (∑' i, G i s) - (G₀ t + ∑' i, G i t) =
      (G₀ s - G₀ t) + ((∑' i, G i s) - ∑' i, G i t) by abel]
    refine (norm_add_le _ _).trans ((add_le_add (hG₀l s t) hdiff).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [hc 0, hc 1, hc 2]
  · exact (hws.tsum_le_tsum hw ((hF.summable 0).mul_left 2)).trans (by
      rw [tsum_mul_left]
      linarith [hF.sum_le 0, hc 0])
  · intro s t
    let v i τ := G i τ + g i τ
    let T τ := (∑' i, G i τ) + ∑' i, g i τ
    have hvb i τ : ‖v i τ‖ ≤ R i :=
      (norm_add_le _ _).trans (by dsimp [R]; linarith [hGb i τ, (hgb i τ).trans (hw i)])
    have hvm i : AEStronglyMeasurable (v i) volume := by
      have hGc : Continuous (G i) :=
        (LipschitzWith.of_dist_le' (K := M i) fun x y => by
          simpa only [dist_eq_norm, Real.norm_eq_abs] using hGl i x y).continuous
      exact hGc.aestronglyMeasurable.add
        (aestronglyMeasurable_const.indicator (s := Ioi (a i 0)) measurableSet_Ioi)
    have hvs τ : HasSum (fun i => v i τ) (T τ) := (hGs τ).hasSum.add (hgs τ).hasSum
    have hTi : IntervalIntegrable T volume s t := by
      have hm : AEStronglyMeasurable T volume :=
        aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
          (fun u => Finset.aestronglyMeasurable_sum u (fun i _ => hvm i))
          (Eventually.of_forall fun τ => by
            have hτ : Tendsto (fun u : Finset ι => ∑ i ∈ u, v i τ) atTop (𝓝 (T τ)) := hvs τ
            simpa only [Finset.sum_apply] using hτ)
      exact intervalIntegrable_bounded hm (fun τ =>
        (hvs τ).norm_le_of_bounded hRs.hasSum (fun i => hvb i τ)) s t
    have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := s) (b := t)
      (fun i (_ : ℝ) => R i) (fun i => (hvm i).restrict)
      (fun i => Eventually.of_forall fun τ _ => hvb i τ)
      (Eventually.of_forall fun _ _ => hRs) intervalIntegrable_const
      (Eventually.of_forall fun τ _ => hvs τ)
    have hF₀int : ∫ τ in s..t, G₀ τ = f₀ t - f₀ s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hf₀.differentiable (by simp) x).hasDerivAt) (hG₀c.intervalIntegrable s t)
    have hconeint : ∫ τ in s..t, T τ =
        (F (coordinateLine t) - f₀ t) - (F (coordinateLine s) - f₀ s) := by
      apply HasSum.unique hint
      convert (hF.hasSum (coordinateLine t)).sub (hF.hasSum (coordinateLine s)) using 1
      · funext i
        exact (hFTC i s t).symm
      · rfl
    simp only [← coordinateLine_apply]
    change F (coordinateLine t) - F (coordinateLine s) =
      ∫ τ in s..t, (G₀ τ + (∑' i, G i τ) + ∑' i, g i τ)
    simp only [add_assoc]
    rw [intervalIntegral.integral_add (hG₀c.intervalIntegrable s t) hTi, hF₀int, hconeint]
    abel

end BoundaryLayers
