/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.Cone.Derivatives
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Profile
import all BoundaryLayers.Proofs.Regularity.SpacesNoKink.Tangent
import all BoundaryLayers.Proofs.Regularity.Principal.Radial

/-! Bounds for the trace and remainder. -/

open Set Filter MeasureTheory Asymptotics Topology
open scoped ContDiff

namespace BoundaryLayers.Principal

open SpacesNoKink

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem radial_trace_annulus {b : ℕ → ℝ} {B : ℝ × Point D → V} (hB : ConeProfile b B)
    (u : Point D) (hu : u ∈ annulus D) :
    ∃ v, ∀ r > 0, ‖B (r, u) - v‖ ≤ b 1 * r := by
  let L : ℝ →L[ℝ] ℝ × Point D := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have hmem (r : ℝ) (hr : 0 < r) : (r, u) ∈ polarDomain (Point D) :=
    ⟨hr, hu⟩
  have hnorm (r : ℝ) : ‖L r‖ = ‖r‖ := by simp [L, Prod.norm_def]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [hnorm])
  have hder (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : HasFDerivAt (fun t => B (t, u))
      ((fderiv ℝ B (r, u)).comp L) r := by
    have hb := (hB.1.contDiffAt (Cone.isOpen_polarDomain.mem_nhds (hmem r hr))).differentiableAt
      (by simp)
    have ht : HasFDerivAt (fun t => (t, u)) L r := by
      simpa [L] using (L.hasFDerivAt (x := r)).add_const (0, u)
    exact hb.hasFDerivAt.comp r ht
  have hbound (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ‖(fderiv ℝ B (r, u)).comp L‖ ≤ b 1 := by
    calc
      _ ≤ ‖fderiv ℝ B (r, u)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ B (r, u)‖ := mul_le_of_le_one_right (norm_nonneg _) hL
      _ ≤ b 1 := by simpa only [norm_iteratedFDeriv_one] using hB.2.1 1 _ (hmem r hr)
  have hlip (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
      ‖B (r, u) - B (s, u)‖ ≤ b 1 * ‖r - s‖ :=
    (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t ht => (hder t ht).hasFDerivWithinAt) hbound hs hr
  let l := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ r in l, 0 < r := self_mem_nhdsWithin
  have h0 : Tendsto (fun r : ℝ => r) l (𝓝 0) := nhdsWithin_le_nhds
  have hc : Cauchy (map (fun r : ℝ => B (r, u)) l) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    let δ := ε / (2 * (|b 1| + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    refine ⟨(fun r : ℝ => B (r, u)) '' Ioo 0 δ, ?_, ?_⟩
    · rw [mem_map]
      filter_upwards [hpos, h0.eventually_lt_const hδ] with r hr hrd
      exact ⟨r, ⟨hr, hrd⟩, rfl⟩
    · rintro _ ⟨r, ⟨hr, hrd⟩, rfl⟩ _ ⟨s, ⟨hs, hsd⟩, rfl⟩
      rw [dist_eq_norm]
      have hdist : ‖r - s‖ ≤ δ := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      calc
        _ ≤ b 1 * ‖r - s‖ := hlip r s hr hs
        _ ≤ (|b 1| + 1) * δ := by gcongr; linarith [le_abs_self (b 1)]
        _ = ε / 2 := by dsimp [δ]; field_simp
        _ < ε := by linarith
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨v, fun r hr => le_of_tendsto_of_tendsto ?_ ?_ (hpos.mono (fun s hs => hlip r s hr hs))⟩
  · exact (tendsto_const_nhds.sub hv).norm
  · simpa [Real.norm_eq_abs, abs_of_pos hr] using
      ((tendsto_const_nhds (x := r)).sub h0).norm.const_mul (b 1)

theorem angularTrace_approx_annulus {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (u : Point D) (ha : u ∈ annulus D) :
    ∀ r > 0, ‖B (r, u) - angularTrace B u‖ ≤ b 1 * r := by
  obtain ⟨c, hc⟩ := radial_trace_annulus hB u ha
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

theorem angularTrace_tendsto {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (u : Point D) (hu : u ∈ annulus D) :
    Tendsto (fun r : ℝ => B (r, u)) (𝓝[>] (0 : ℝ)) (𝓝 (angularTrace B u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl : Tendsto (fun r : ℝ => b 1 * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (b 1)
  filter_upwards [self_mem_nhdsWithin, hl.eventually_lt_const hε] with r (hr : 0 < r) hε'
  exact (by simpa only [dist_eq_norm] using angularTrace_approx_annulus hB u hu r hr :
    dist (B (r, u)) (angularTrace B u) ≤ b 1 * r).trans_lt hε'

private theorem angularTrace_bound_aux {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (j : ℕ) (u : Point D) (hu : u ∈ annulus D) {r : ℝ} (hr : r ∈ Ioo 0 2) :
    ‖iteratedFDeriv ℝ j (angularTrace B) u‖ ≤ b j + r * b (j + 1) := by
  let U := Ioo (0 : ℝ) 2 ×ˢ annulus D
  let Q (z : ℝ × Point D) := z.1⁻¹ • (B z - angularTrace B z.2)
  have hU : U ⊆ polarDomain (Point D) := fun _ hz => ⟨hz.1.1, hz.2⟩
  have hsm : ContDiffOn ℝ ∞ Q (polarDomain (Point D)) := by
    apply (contDiffOn_fst.inv (fun _ hz => (mem_Ioi.mp hz.1).ne')).smul
    exact hB.1.sub ((angularTrace_smooth hB).comp contDiffOn_snd (fun _ hz => hz.2))
  have he : angularTrace B =ᶠ[𝓝 u] fun y => B (r, y) - r • Q (r, y) := by
    refine Eventually.of_forall fun y => ?_
    simp [Q, smul_smul, mul_inv_cancel₀ hr.1.ne', sub_sub_cancel]
  have hmem : (r, u) ∈ polarDomain (Point D) := ⟨hr.1, hu⟩
  have hQs : ContDiffAt ℝ ∞ (fun y => Q (r, y)) u :=
    (hsm.contDiffAt (Cone.isOpen_polarDomain.mem_nhds hmem)).comp u
      (contDiffAt_const.prodMk contDiffAt_id)
  have hBs : ContDiffAt ℝ ∞ (fun y => B (r, y)) u :=
    (hB.1.contDiffAt (Cone.isOpen_polarDomain.mem_nhds hmem)).comp u
      (contDiffAt_const.prodMk contDiffAt_id)
  have hsec (F : ℝ × Point D → V) (hs : ContDiffOn ℝ ∞ F (polarDomain (Point D))) :
      ‖iteratedFDeriv ℝ j (fun y => F (r, y)) u‖ ≤ ‖iteratedFDeriv ℝ j F (r, u)‖ := by
    rw [show (fun y => F (r, y)) = F ∘ radiusSection r from rfl, section_bound hs hr.1 hu j]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    rw [Finset.prod_const, Finset.card_fin]
    refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp [Prod.norm_def]
  have hQ : ‖iteratedFDeriv ℝ j Q (r, u)‖ ≤ b (j + 1) := radial_quotient_trace_bound (open_annulus D) (hB.1.mono hU)
    (fun m z hz => hB.2.1 m z (hU hz)) (angularTrace_tendsto hB) j (r, u) ⟨hr, hu⟩
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,
    fun_iteratedFDeriv_sub_apply (hBs.of_le (by simp)) ((hQs.const_smul r).of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (hQs.of_le (by simp))]
  refine (norm_sub_le _ _).trans (add_le_add ((hsec B hB.1).trans (hB.2.1 j _ hmem)) ?_)
  rw [norm_smul, Real.norm_of_nonneg hr.1.le]
  exact mul_le_mul_of_nonneg_left ((hsec Q hsm).trans hQ) hr.1.le

theorem angularTrace_bound {b : ℕ → ℝ} {B : ℝ × Point D → V}
    (hB : ConeProfile b B) (j : ℕ) (u : Point D) (hu : u ∈ annulus D) :
    ‖iteratedFDeriv ℝ j (angularTrace B) u‖ ≤ b j := by
  have hl : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (hl.mul_const (b (j + 1))).const_add (b j)
  rw [zero_mul, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, hl.eventually_lt_const (by norm_num : (0 : ℝ) < 2)]
    with r hr hr₂
  exact angularTrace_bound_aux hB j u hu ⟨hr, hr₂⟩

end BoundaryLayers.Principal
