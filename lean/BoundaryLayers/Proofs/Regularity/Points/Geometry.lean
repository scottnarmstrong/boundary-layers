/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Kernel
import all BoundaryLayers.Proofs.Regularity.LocalForm.Geometry
import all BoundaryLayers.Proofs.Regularity.Charts.Main

/-! Smooth normal coordinates. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.PointExpansion

variable {D : ℕ}

private theorem normal_injective (Ω : Domain (D + 1)) : InjOn Ω.normal (boundary Ω) := by
  obtain ⟨c, hc, hl⟩ := LocalForm.normal_dist_lower Ω
  intro x hx y hy hxy
  have hb := hl x hx y hy
  rw [hxy, sub_self, norm_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hb hc) (norm_nonneg _)))

private theorem local_radial_inverse {U : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ x ∈ U, ‖n x‖ = 1)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ n x)) {a : Point D} (ha : a ∈ U)
    {s : ℝ} (hs : 0 < s) :
    ∃ J : Point (D + 1) → ℝ × Point D, ContDiffAt ℝ ∞ J (s • n a) ∧ J (s • n a) = (s, a) ∧
      ∀ᶠ w in 𝓝 (s • n a), 0 < (J w).1 ∧ (J w).2 ∈ U ∧ w = (J w).1 • n (J w).2 := by
  let p : ℝ × Point D → Point (D + 1) := fun z => z.1 • n z.2
  let q : ℝ × Point D := (s, a)
  let T : (ℝ × Point D) →L[ℝ] Point (D + 1) :=
    (ContinuousLinearMap.fst ℝ ℝ (Point D)).smulRight (n a) +
      s • (fderiv ℝ n a).comp (ContinuousLinearMap.snd ℝ ℝ (Point D))
  have hU' := hU.mem_nhds ha
  have hna := (hn a ha).contDiffAt hU'
  have hn' := hna.differentiableAt (by simp)
  have hp : ContDiffAt ℝ ∞ p q := contDiffAt_fst.smul (hna.comp q contDiffAt_snd)
  have hpd : HasFDerivAt p T q := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ (Point D)).hasFDerivAt (x := q)
    have hg := hn'.hasFDerivAt.comp q
      (ContinuousLinearMap.snd ℝ ℝ (Point D)).hasFDerivAt
    have he : ((Prod.fst : ℝ × Point D → ℝ) • (n ∘ Prod.snd)) = p := by funext z; rfl
    rw [← he]
    simpa [T, q, add_comm] using hf.smul hg
  have htangent (v : Point D) : inner ℝ (n a) (fderiv ℝ n a v) = 0 := by
    have hsq : (fun x => ‖n x‖ ^ 2) =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
      filter_upwards [hU'] with x hx
      simp [hu x hx]
    have he := (hn'.hasFDerivAt.norm_sq.congr_of_eventuallyEq hsq.symm).unique
      (hasFDerivAt_const (1 : ℝ) a)
    simpa [innerSL_apply_apply] using DFunLike.congr_fun he v
  have hTinj : Function.Injective T := by
    apply T.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    change z.1 • n a + s • fderiv ℝ n a z.2 = 0 at hz
    have h1 := congrArg (inner ℝ (n a)) hz
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu a ha, one_pow, mul_one, htangent, mul_zero, add_zero, inner_zero_right] at h1
    rw [h1, zero_smul, zero_add] at hz
    exact Prod.ext h1 (hi a ha (by simpa using (smul_eq_zero.mp hz).resolve_left hs.ne'))
  have hdim : Module.finrank ℝ (ℝ × Point D) = Module.finrank ℝ (Point (D + 1)) := by
    simp [Module.finrank_prod, Point, add_comm]
  obtain ⟨L, hL⟩ := RegCharts.equiv_of_injective T hTinj hdim
  rw [← hL] at hpd
  let M := hp.toOpenPartialHomeomorph p hpd (by simp)
  have hq : p q ∈ M.target := hp.image_mem_toOpenPartialHomeomorph_target hpd (by simp)
  have hJ : ContDiffAt ℝ ∞ M.symm (p q) := hp.to_localInverse hpd (by simp)
  have hJq : M.symm (p q) = q := hp.localInverse_apply_image hpd (by simp)
  refine ⟨M.symm, hJ, hJq, ?_⟩
  have hUq : Ioi (0 : ℝ) ×ˢ U ∈ 𝓝 (M.symm (p q)) := by
    rw [hJq]
    exact (isOpen_Ioi.prod hU).mem_nhds ⟨hs, ha⟩
  filter_upwards [M.open_target.mem_nhds hq, hJ.continuousAt hUq] with w hw hw'
  exact ⟨hw'.1, hw'.2, (M.right_inv hw).symm⟩

/-- The inverse of the normal map extends smoothly along positive rays. -/
public theorem exists_normal_inverse (hD : 1 ≤ D) (Ω : Domain (D + 1)) :
    ∃ X : Point (D + 1) → Point (D + 1), ContDiffOn ℝ ∞ X {n | n ≠ 0} ∧
      ∀ x ∈ boundary Ω, X (Ω.normal x) = x := by
  classical
  let u : Point (D + 1) → Point (D + 1) := fun n => ‖n‖⁻¹ • n
  let X : Point (D + 1) → Point (D + 1) := fun n =>
    if h : ∃ x ∈ boundary Ω, Ω.normal x = u n then h.choose else 0
  have hX {n x} (hx : x ∈ boundary Ω) (hn : Ω.normal x = u n) : X n = x := by
    have h : ∃ z ∈ boundary Ω, Ω.normal z = u n := ⟨x, hx, hn⟩
    dsimp only [X]
    rw [dite_eq_left h]
    exact normal_injective Ω h.choose_spec.1 hx (h.choose_spec.2.trans hn.symm)
  obtain ⟨_, _, _, hunit⟩ := Ω.definingFunction
  refine ⟨X, ?_, fun x hx => hX hx (by simp [u, (hunit x hx).2.1])⟩
  intro n hn
  have hn0 : n ≠ 0 := hn
  have hu : ContDiffAt ℝ ∞ u n :=
    ((contDiffAt_norm ℝ hn0).inv (norm_ne_zero_iff.mpr hn0)).smul contDiffAt_id
  by_cases h : ∃ x ∈ boundary Ω, Ω.normal x = u n
  · obtain ⟨x, hx, hnx⟩ := h
    obtain ⟨U, ψ, hψ, a, ha, rfl⟩ := (RegCharts.proof D Ω hD).1 x hx
    obtain ⟨hs, _, hu', hi⟩ := LocalForm.chartNormal_facts hψ
    have hn' : ‖n‖ • (Ω.normal ∘ ψ) a = n := by
      change ‖n‖ • Ω.normal (ψ a) = n
      rw [hnx]
      change ‖n‖ • (‖n‖⁻¹ • n) = n
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn0), one_smul]
    obtain ⟨J, hJ, hJa, hJe⟩ := local_radial_inverse hψ.isOpen hs hu' hi ha
      (norm_pos_iff.mpr hn0)
    rw [hn'] at hJ hJa hJe
    have hψJ : ContDiffAt ℝ ∞ (fun w => ψ (J w).2) n := by
      have hh : (J n).2 = a := congrArg Prod.snd hJa
      have ht := (hψ.smooth a ha).contDiffAt (hψ.isOpen.mem_nhds ha)
      rw [← hh] at ht
      exact ht.comp n (contDiffAt_snd.comp n hJ)
    apply (hψJ.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hJe] with w ⟨ht, hU, hw⟩
    refine hX (hψ.mapsTo _ hU) ?_
    have hnorm : ‖w‖ = (J w).1 := by
      nth_rw 1 [hw]
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      change (J w).1 * ‖Ω.normal (ψ (J w).2)‖ = (J w).1
      rw [hu' _ hU, mul_one]
    change Ω.normal (ψ (J w).2) = ‖w‖⁻¹ • w
    rw [hnorm]
    calc
      Ω.normal (ψ (J w).2) = (J w).1⁻¹ • ((J w).1 • Ω.normal (ψ (J w).2)) := by
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      _ = _ := congrArg (fun z => (J w).1⁻¹ • z) hw.symm
  · have hbc : IsCompact (boundary Ω) :=
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, Ω.bounded.closure⟩).of_isClosed_subset
        isClosed_frontier frontier_subset_closure
    obtain ⟨V, _, hV, hs⟩ := Ω.smoothNormal
    have hc := (hbc.image_of_continuousOn (hs.continuousOn.mono hV)).isClosed
    have hv : u n ∈ (Ω.normal '' boundary Ω)ᶜ := h
    apply ((contDiffAt_const (c := (0 : Point (D + 1)))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hu.continuousAt (hc.isOpen_compl.mem_nhds hv)] with w hw
    exact dite_eq_right hw

end BoundaryLayers.PointExpansion
