/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Graphs.Energy
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Bounded potentials in a dissipative evolution. -/

open Set

namespace BoundaryLayers.SlowSolutionProof

private theorem bounded_energy_nonneg {E e : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : ContinuousOn E (Ici 0)) (hd : ∀ t > 0, HasDerivAt E (e t) t)
    (he : ∀ t > 0, e t ≤ -(a * E t ^ 2)) :
    ∀ t ≥ 0, 0 ≤ E t := by
  have hmono : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      rw [(hd t ht).deriv]
      exact (he t ht).trans (neg_nonpos.mpr (mul_nonneg ha.le (sq_nonneg _)))
  intro s hs
  by_contra! hneg
  have hneg' (t : ℝ) (ht : s ≤ t) : E t < 0 :=
    (hmono hs (hs.trans ht) ht).trans_lt hneg
  let F : ℝ → ℝ := fun t => a * t - (E t)⁻¹
  have hF : AntitoneOn F (Ici s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (continuousOn_const.mul continuousOn_id).sub
        ((hc.mono fun _ ht => hs.trans ht).inv₀ fun t ht => (hneg' t ht).ne)
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      have ht0 := hs.trans_lt ht
      have hn := (hneg' t ht.le).ne
      exact (((hasDerivAt_id t).const_mul a).sub ((hd t ht0).inv hn)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      have ht0 := hs.trans_lt ht
      have hn := (hneg' t ht.le).ne
      have hD : HasDerivAt F (a * 1 - -e t / E t ^ 2) t :=
        ((hasDerivAt_id t).const_mul a).sub ((hd t ht0).inv hn)
      rw [hD.deriv]
      simp only [mul_one]
      have hsq : 0 < E t ^ 2 := sq_pos_of_ne_zero hn
      have hquot : a ≤ -e t / E t ^ 2 := by
        apply (le_div_iff₀ hsq).2
        linarith [he t ht0]
      linarith
  let t := s - (E s)⁻¹ / a
  have hst : s ≤ t := by
    have hi : (E s)⁻¹ / a < 0 := div_neg_of_neg_of_pos (inv_lt_zero.mpr hneg) ha
    dsimp [t]
    linarith
  have h := hF (show s ∈ Ici s from le_rfl) hst hst
  have hi : (E t)⁻¹ < 0 := inv_lt_zero.mpr (hneg' t hst)
  have ht : a * t = a * s - (E s)⁻¹ := by
    dsimp [t]
    field_simp [ha.ne']
  change a * t - (E t)⁻¹ ≤ a * s - (E s)⁻¹ at h
  linarith

open scoped InnerProductSpace

public theorem bounded_state_zero {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {M : U × U →L[ℂ] U × U} {a K B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hM : GraphDissipative a K M) {z : ℝ → U × U}
    (hc : ContinuousOn z (Ici 0)) (hd : ∀ t > 0, HasDerivAt z (M (z t)) t)
    (hb : ∀ t ≥ 0, ‖(z t).1‖ ≤ B)
    (hzero : (z 0).1 = 0 ∨ (z 0).2 = 0) :
    ∀ t ≥ 0, z t = 0 := by
  let E : ℝ → ℝ := fun t => (inner ℂ (z t).1 (z t).2).re
  let e : ℝ → ℝ := fun t =>
    (inner ℂ (M (z t)).1 (z t).2).re + (inner ℂ (z t).1 (M (z t)).2).re
  have hec : ContinuousOn E (Ici 0) :=
    Complex.reCLM.continuous.comp_continuousOn (hc.fst.inner hc.snd)
  have hed (t : ℝ) (ht : 0 < t) : HasDerivAt E (e t) t := by
    have h1 : HasDerivAt (fun r => (z r).1) (M (z t)).1 t := (hd t ht).fst
    have h2 : HasDerivAt (fun r => (z r).2) (M (z t)).2 t := (hd t ht).snd
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1.inner ℂ h2)
    simpa only [E, e, Function.comp_apply, Complex.reCLM_apply, Complex.add_re, add_comm, one_mul] using hh.const_mul 1
  have he (t : ℝ) (ht : 0 < t) : e t ≤ -(a * (‖(z t).1‖ ^ 2 + ‖(z t).2‖ ^ 2)) :=
    hM.2 (z t)
  have hE (t : ℝ) (ht : 0 ≤ t) : E t ^ 2 ≤ B ^ 2 * ‖(z t).2‖ ^ 2 := by
    have hi : |E t| ≤ B * ‖(z t).2‖ :=
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))
    rw [← mul_pow, ← sq_abs (E t)]
    gcongr
  have hp : 0 < a / B ^ 2 := div_pos ha (pow_pos hB _)
  have hedle (t : ℝ) (ht : 0 < t) : e t ≤ -(a / B ^ 2 * E t ^ 2) := by
    have hq : E t ^ 2 / B ^ 2 ≤ ‖(z t).2‖ ^ 2 :=
      (div_le_iff₀ (pow_pos hB 2)).2 (by rw [mul_comm]; exact hE t ht.le)
    have hq' : E t ^ 2 / B ^ 2 ≤ ‖(z t).1‖ ^ 2 + ‖(z t).2‖ ^ 2 :=
      hq.trans (le_add_of_nonneg_left (sq_nonneg ‖(z t).1‖))
    have hh : a / B ^ 2 * E t ^ 2 ≤ a * (‖(z t).1‖ ^ 2 + ‖(z t).2‖ ^ 2) := by
      rw [show a / B ^ 2 * E t ^ 2 = a * (E t ^ 2 / B ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hq' ha.le
    exact (he t ht).trans (neg_le_neg hh)
  have hen := bounded_energy_nonneg hp hec hed hedle
  have hm : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hec
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      exact (hed t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      rw [(hed t ht).deriv]
      exact (he t ht).trans (neg_nonpos.mpr (by positivity))
  have hE0 : E 0 = 0 := by
    rcases hzero with h | h <;> simp [E, h]
  have hvan (t : ℝ) (ht : 0 ≤ t) : E t = 0 :=
    le_antisymm ((hm (le_rfl : 0 ∈ Ici (0 : ℝ)) ht ht).trans_eq hE0) (hen t ht)
  have hz (t : ℝ) (ht : 0 < t) : z t = 0 := by
    have hloc : E =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hvan s (mem_Ioi.mp hs).le
    have hdt : e t = 0 :=
      (hed t ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc)
    have hle := he t ht
    rw [hdt, le_neg] at hle
    have hsq : ‖(z t).1‖ ^ 2 + ‖(z t).2‖ ^ 2 ≤ 0 := by
      exact nonpos_of_mul_nonpos_right (by simpa using hle) ha
    exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(z t).2‖]))
      (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(z t).1‖]))
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · apply (isClosed_singleton : IsClosed ({0} : Set (U × U))).mem_of_tendsto
      (hc 0 le_rfl |>.mono Ioi_subset_Ici_self : Filter.Tendsto z (nhdsWithin 0 (Ioi 0)) (nhds (z 0)))
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hz s hs
  · exact hz t ht

end BoundaryLayers.SlowSolutionProof
