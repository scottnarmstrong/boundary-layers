/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSharp.Differences
import all BoundaryLayers.Proofs.Regularity.Cone.Differences
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! A distributional criterion for linearity of the tangent. -/

public section

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

namespace BoundaryLayers.SpacesSharp

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem iteratedFDeriv_smooth {g : Point D → V} (hg : LocallyIntegrable g volume)
    {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (n : ℕ)
    (x : Point D) (v : Fin n → Point D) :
    iteratedFDeriv ℝ n (φ ⋆[lsmul ℝ ℝ, volume] g) x v =
      ∫ t, iteratedFDeriv ℝ n φ (x - t) v • g t := by
  induction n generalizing x with
  | zero => simp only [iteratedFDeriv_zero_apply, convolution_lsmul_swap]
  | succ n ih =>
    let ψ (t : Point D) := iteratedFDeriv ℝ n φ t (Fin.tail v)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Point D) ℝ (Fin.tail v)
    have hψ : ContDiff ℝ ∞ ψ := ev.contDiff.comp (hφ.iteratedFDeriv_right (by simp))
    have hψc : HasCompactSupport ψ := (hφc.iteratedFDeriv n).comp_left (map_zero ev)
    have hc : ContDiff ℝ ∞ (φ ⋆[lsmul ℝ ℝ, volume] g) :=
      hφc.contDiff_convolution_left _ hφ hg
    rw [(hc.differentiable_iteratedFDeriv (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
        x).iteratedFDeriv_succ_apply_left',
      show (fun y => iteratedFDeriv ℝ n (φ ⋆[lsmul ℝ ℝ, volume] g) y (Fin.tail v)) =
        ψ ⋆[lsmul ℝ ℝ, volume] g from funext fun y => (ih y (Fin.tail v)).trans
          (convolution_lsmul_swap (f := ψ) (g := g) (x := y)).symm]
    rw [← convolution_flip, (hψc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hg
      (hψ.of_le (by simp)) x).fderiv, convolution_precompR_apply (lsmul ℝ ℝ).flip hg
      (hψc.fderiv ℝ) (hψ.continuous_fderiv (by simp)), convolution_def]
    congr with t
    change fderiv ℝ ψ (x - t) (v 0) • g t = _
    rw [(hφ.differentiable_iteratedFDeriv (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
        (x - t)).iteratedFDeriv_succ_apply_left']

theorem not_weakly_flat {T : Point D → V} {M : ℝ}
    (hLip : ∀ y z, ‖T y - T z‖ ≤ M * ‖y - z‖)
    (hHom : ∀ s ≥ (0 : ℝ), ∀ z, T (s • z) = s • T z)
    (hNonlin : ∀ A : Point D →L[ℝ] V, T ≠ A) {J : ℕ} (hJ : 2 ≤ J) :
    ∃ (φ : Point D → ℝ) (v : Fin J → Point D), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ t, iteratedFDeriv ℝ J φ t v • T t) ≠ 0 := by
  by_contra! hflat
  let g (x : Point D) := T (-x)
  have hTc : Continuous T :=
    (LipschitzWith.of_dist_le' (K := M) fun y z => by simpa [dist_eq_norm] using hLip y z).continuous
  have hgc : Continuous g := hTc.comp continuous_neg
  have hg : LocallyIntegrable g volume := hgc.locallyIntegrable
  let s (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let bump (n : ℕ) : ContDiffBump (0 : Point D) := ⟨s n / 2, s n, by dsimp [s]; positivity,
    by have hs : 0 < s n := by dsimp [s]; positivity
       linarith⟩
  let φ n := (bump n).normed volume
  let gₙ n := φ n ⋆[lsmul ℝ ℝ, volume] g
  have hc (n : ℕ) : ContDiff ℝ ∞ (gₙ n) :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (bump n).contDiff_normed hg
  have hd (n : ℕ) (x : Point D) : iteratedFDeriv ℝ J (gₙ n) x = 0 := by
    ext v
    rw [zero_apply, iteratedFDeriv_smooth hg
      (bump n).contDiff_normed (bump n).hasCompactSupport_normed]
    rw [← integral_neg_eq_self (μ := (volume : Measure (Point D)))]
    dsimp only [g]
    simp only [sub_neg_eq_add, neg_neg]
    have hφ : ContDiff ℝ ∞ (φ n) := (bump n).contDiff_normed
    have hshift : ContDiff ℝ ∞ (fun t => φ n (x + t)) :=
      hφ.comp (contDiff_const.add contDiff_id)
    have hshiftc : HasCompactSupport (fun t => φ n (x + t)) :=
      (bump n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.addLeft x)
    simpa only [iteratedFDeriv_comp_add_left] using hflat (fun t => φ n (x + t)) v hshift hshiftc
  have hlim (z : Point D) : Tendsto (fun n => gₙ n z) atTop (𝓝 (g z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (by simpa [bump, s, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      hgc z
  have hdiff (u z : Point D) : ((fwdDiff u)^[J] g) z = 0 := by
    have hlim' (m : ℕ) (w : Point D) :
        Tendsto (fun n => ((fwdDiff u)^[m] (gₙ n)) w) atTop (𝓝 (((fwdDiff u)^[m] g) w)) := by
      induction m generalizing w with
      | zero => exact hlim w
      | succ m ih =>
        simpa only [iterate_succ_apply', fwdDiff] using (ih (w + u)).sub (ih w)
    apply tendsto_nhds_unique (hlim' J z)
    apply tendsto_const_nhds.congr
    intro n
    symm
    apply norm_eq_zero.mp
    have h := Cone.diff_le J isOpen_univ convex_univ (hc n).contDiffOn
      (fun x _ => le_of_eq (by rw [hd, norm_zero])) (mem_univ z) (mem_univ (z + (J : ℝ) • u))
    simpa using h
  obtain ⟨u, z, hz⟩ := exists_diff_ne_zero hLip hHom hNonlin J hJ
  have hsym (m : ℕ) (w : Point D) : ((fwdDiff (-u))^[m] g) (-w) = ((fwdDiff u)^[m] T) w := by
    induction m generalizing w with
    | zero => simp [g]
    | succ m ih =>
      simpa only [iterate_succ_apply', fwdDiff, neg_add] using
        congrArg₂ (· - ·) (ih (w + u)) (ih w)
  exact hz ((hsym J z).symm.trans (hdiff (-u) (-z)))

theorem exists_weak_diff_test {T : Point D → V} {M : ℝ}
    (hLip : ∀ y z, ‖T y - T z‖ ≤ M * ‖y - z‖)
    (hHom : ∀ s ≥ (0 : ℝ), ∀ z, T (s • z) = s • T z)
    (hNonlin : ∀ A : Point D →L[ℝ] V, T ≠ A) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (φ : Point D → ℝ) (v : Fin k → Point D) (h : Point D),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        (∫ t, iteratedFDeriv ℝ k φ t v • (T (t + h) - T t)) ≠ 0 := by
  obtain ⟨φ, v, hφ, hφc, hv⟩ := not_weakly_flat hLip hHom hNonlin (show 2 ≤ k + 1 by omega)
  let g (t : Point D) := T (-t)
  let S := φ ⋆[lsmul ℝ ℝ, volume] g
  let ψ (t : Point D) := iteratedFDeriv ℝ k φ t (Fin.tail v)
  have hT : Continuous T :=
    (LipschitzWith.of_dist_le' (K := M) fun y z => by simpa [dist_eq_norm] using hLip y z).continuous
  have hg : LocallyIntegrable g volume := (hT.comp continuous_neg).locallyIntegrable
  have hS : ContDiff ℝ ∞ S := hφc.contDiff_convolution_left _ hφ hg
  have hpair (x : Point D) :
      iteratedFDeriv ℝ k S x (Fin.tail v) = ∫ t, ψ t • T (t + -x) := by
    dsimp only [S]
    rw [iteratedFDeriv_smooth hg hφ hφc, ← integral_neg_eq_self (μ := (volume : Measure (Point D)))]
    simp only [g, sub_neg_eq_add, neg_neg]
    rw [← integral_add_right_eq_self (fun t => ψ t • T (t + -x)) x]
    congr with t
    change ψ (x + t) • T t = ψ (t + x) • T (t + x + -x)
    rw [add_comm x t, add_neg_cancel_right]
  by_contra! hall
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Point D) ℝ (Fin.tail v)
  have hψ : Continuous ψ := ev.continuous.comp (hφ.continuous_iteratedFDeriv (m := k) (by simp))
  have hψc : HasCompactSupport ψ := (hφc.iteratedFDeriv k).comp_left (map_zero ev)
  have hconst : (fun x => iteratedFDeriv ℝ k S x (Fin.tail v)) =
      fun _ => iteratedFDeriv ℝ k S 0 (Fin.tail v) := by
    funext x
    rw [hpair, hpair]
    simp only [neg_zero, add_zero]
    have hz := hall φ (Fin.tail v) (-x) hφ hφc
    simp only [smul_sub] at hz
    have hi : Integrable (fun t => ψ t • T (t + -x)) volume :=
      ((hT.comp (continuous_id.add continuous_const)).locallyIntegrable).integrable_smul_left_of_hasCompactSupport
          hψ hψc
    change (∫ t, ψ t • T (t + -x) - ψ t • T t) = 0 at hz
    rw [integral_sub hi (hT.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψ hψc)] at hz
    exact sub_eq_zero.mp hz
  have hzero : iteratedFDeriv ℝ (k + 1) S 0 v = 0 := by
    rw [(hS.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
        0).iteratedFDeriv_succ_apply_left',
      hconst]
    simp
  dsimp only [S] at hzero
  rw [iteratedFDeriv_smooth hg hφ hφc, ← integral_neg_eq_self (μ := (volume : Measure (Point D)))] at hzero
  exact hv (by simpa only [zero_sub, g, neg_neg] using hzero)

end BoundaryLayers.SpacesSharp
