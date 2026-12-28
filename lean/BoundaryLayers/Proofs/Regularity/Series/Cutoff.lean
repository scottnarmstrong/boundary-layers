/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.RadialQuotient
public import BoundaryLayers.Defs.Regularity.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import all BoundaryLayers.Proofs.Regularity.Series.RadialQuotient

/-! Cutoff profiles for the series of cones. -/

open Set Metric Filter
open scoped ContDiff Topology

namespace BoundaryLayers.Series

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[expose] public section

/-- The cutoff in the tangential cap radius, in polar coordinates. -/
noncomputable def polarCutoff (ε : ℝ) (z : ℝ × Point D) : ℝ :=
  1 - Real.smoothTransition (ε⁻¹ * z.1 * ‖z.2‖ - 1)

/-- The cut off radial quotient of a function with constant trace. -/
noncomputable def cutoffProfile (ε : ℝ) (f : ℝ × Point D → V) (c : V) (z : ℝ × Point D) : V :=
  polarCutoff ε z • (z.1⁻¹ • (f z - c))

end

public theorem polarCutoff_eq_one {ε : ℝ} {z : ℝ × Point D} (hε : 0 < ε) (hz : z.1 * ‖z.2‖ ≤ ε) :
    polarCutoff ε z = 1 := by
  rw [polarCutoff, Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [mul_assoc, sub_nonpos, inv_mul_le_iff₀ hε, mul_one]
  exact hz

public theorem polarCutoff_eq_zero {ε : ℝ} {z : ℝ × Point D} (hε : 0 < ε)
    (hz : 2 * ε ≤ z.1 * ‖z.2‖) : polarCutoff ε z = 0 := by
  rw [polarCutoff, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_sub_iff_add_le, mul_assoc, le_inv_mul_iff₀ hε]
  linarith

private theorem cutoff_smooth (ε : ℝ) {z : ℝ × Point D} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (polarCutoff ε) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℝ × Point D => ‖w.2‖) z :=
    (contDiffAt_norm ℝ hz).comp z contDiffAt_snd
  have harg : ContDiffAt ℝ ∞ (fun w : ℝ × Point D => ε⁻¹ * w.1 * ‖w.2‖ - 1) z :=
    ((contDiffAt_const.mul contDiffAt_fst).mul hn).sub contDiffAt_const
  exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp z harg)

/-- The quotient formula commutes with a continuous linear map. -/
public theorem map_cutoffProfile {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : V →L[ℝ] W) (ε : ℝ) (f : ℝ × Point D → V) (c : V) (z : ℝ × Point D) :
    J (cutoffProfile ε f c z) = cutoffProfile ε (J ∘ f) (J c) z := by
  simp only [cutoffProfile, map_smul, map_sub, Function.comp_apply]

/-- Cutoffs vanish at radii beyond four times the cap radius. -/
public theorem cutoffProfile_eq_zero {ε : ℝ} (hε : 0 < ε)
    (f : ℝ × Point D → V) (c : V) {z : ℝ × Point D} (hz : z ∈ polarDomain (Point D))
    (hr : 4 * ε ≤ z.1) : cutoffProfile ε f c z = 0 := by
  have hθ : 1 / 2 < ‖z.2‖ := hz.2.1
  have hm := mul_le_mul hr hθ.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (show 0 ≤ z.1 from hz.1.le)
  rw [cutoffProfile, polarCutoff_eq_zero hε (by linarith), zero_smul]

/-- The derivative cost of the cutoff depends only on dimension and order. -/
public theorem polarCutoff_bound (D i : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : ℝ × Point D,
      z ∈ polarDomain (Point D) → z.1 < 5 * ε →
      ‖iteratedFDeriv ℝ i (polarCutoff ε) z‖ ≤ A * ε⁻¹ ^ i := by
  let U : Set (ℝ × Point D) := {z | z.2 ≠ 0}
  have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_snd
  have hc : ContDiffOn ℝ ∞ (polarCutoff 1 : ℝ × Point D → ℝ) U :=
    fun z hz => (cutoff_smooth 1 hz).contDiffWithinAt
  let T := Icc (0 : ℝ) 5 ×ˢ {θ : Point D | 1 / 2 ≤ ‖θ‖ ∧ ‖θ‖ ≤ 2}
  have hT : IsCompact T := by
    have he : {θ : Point D | 1 / 2 ≤ ‖θ‖ ∧ ‖θ‖ ≤ 2} =
        closedBall (0 : Point D) 2 ∩ {θ | 1 / 2 ≤ ‖θ‖} := by
      ext θ
      simp [and_comm]
    rw [show T = Icc (0 : ℝ) 5 ×ˢ _ from rfl, he]
    exact isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))
  have hsub : T ⊆ U := by
    intro z hz he
    have hlo : 1 / 2 ≤ ‖z.2‖ := hz.2.1
    norm_num [he] at hlo
  have hi : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
  have hcont := (ContinuousOn.continuousOn_iteratedFDeriv hc hU hi).norm.mono hsub
  obtain ⟨A, hA⟩ := (hT.bddAbove_image hcont)
  refine ⟨max 0 A, le_max_left _ _, fun ε hε hε' z hz hr => ?_⟩
  let g := radialScale (E := Point D) ε⁻¹
  have hgz : g z ∈ T := by
    change (ε⁻¹ * z.1, z.2) ∈ T
    refine ⟨⟨by exact mul_nonneg (inv_nonneg.mpr hε.le) hz.1.le, ?_⟩,
      ⟨hz.2.1.le, hz.2.2.le⟩⟩
    exact ((inv_mul_lt_iff₀ hε).2 (by linarith)).le
  have hA' : ‖iteratedFDeriv ℝ i (polarCutoff 1) (g z)‖ ≤ max 0 A :=
    (hA (mem_image_of_mem _ hgz)).trans (le_max_right _ _)
  have hpre : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  have hmem : z ∈ g ⁻¹' U := show g z ∈ U from hsub hgz
  have hcomp := g.iteratedFDerivWithin_comp_right hc hU.uniqueDiffOn hpre.uniqueDiffOn (hsub hgz) hi
  rw [iteratedFDerivWithin_of_isOpen i hpre hmem, iteratedFDerivWithin_of_isOpen i hU (hsub hgz)] at hcomp
  have heq : polarCutoff ε = (polarCutoff 1 : ℝ × Point D → ℝ) ∘ g := by
    funext w
    simp [Function.comp_apply, polarCutoff, g, radialScale_apply]
  have hgn : ‖g‖ ≤ ε⁻¹ := by
    refine g.opNorm_le_bound (inv_nonneg.mpr hε.le) fun w => ?_
    rw [show g w = (ε⁻¹ * w.1, w.2) from rfl, Prod.norm_def, Prod.norm_def,
      max_le_iff, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    refine ⟨mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hε.le), ?_⟩
    calc
      ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_right _ _
      _ ≤ ε⁻¹ * max ‖w.1‖ ‖w.2‖ :=
        le_mul_of_one_le_left (le_trans (norm_nonneg _) (le_max_right _ _)) ((one_le_inv₀ hε).2 hε')
  rw [heq, hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  gcongr

/-- Local radial bounds give a smooth profile with the support and derivative bounds of a cone. -/
public theorem cutoff_profile (D : ℕ) :
    ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        (ε : ℝ) (M : ℕ → ℝ) (f : ℝ × Point D → V) (c : V),
        0 < ε → 5 * ε ≤ 1 → (∀ j, 0 ≤ M j) →
        let U := Ioo (0 : ℝ) (5 * ε) ×ˢ {θ : Point D | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}
        ContDiffOn ℝ ∞ f U →
        (∀ j z, z ∈ U → ‖iteratedFDeriv ℝ j f z‖ ≤ M j) →
        (∀ θ : Point D, 1 / 2 < ‖θ‖ → ‖θ‖ < 2 →
          Tendsto (fun r : ℝ => f (r, θ)) (𝓝[>] 0) (𝓝 c)) →
        ConeProfile
          (fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A i * ε⁻¹ ^ i) * M (j - i + 1))
          (cutoffProfile ε f c) := by
  choose A hA hbA using polarCutoff_bound D
  refine ⟨A, hA, ?_⟩
  intro V _ _ _ ε M f c hε hε' hM U hf hb ht
  let Θ : Set (Point D) := {θ | 1 / 2 < ‖θ‖ ∧ ‖θ‖ < 2}
  have hΘ : IsOpen Θ := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hU : IsOpen U := isOpen_Ioo.prod hΘ
  have hP : IsOpen (polarDomain (Point D)) := isOpen_Ioi.prod hΘ
  let Q (z : ℝ × Point D) := z.1⁻¹ • (f z - c)
  have hQ : ContDiffOn ℝ ∞ Q U := by
    have hfst : ContDiffOn ℝ ∞ (fun z : ℝ × Point D => z.1⁻¹) U :=
      contDiffOn_fst.inv (fun z (hz : z ∈ U) => hz.1.1.ne')
    exact hfst.smul (hf.sub contDiffOn_const)
  have hχ : ContDiffOn ℝ ∞ (polarCutoff ε) U := by
    intro z hz
    refine (cutoff_smooth ε ?_).contDiffWithinAt
    intro h
    have hθ : 1 / 2 < ‖z.2‖ := hz.2.1
    norm_num [h] at hθ
  have hcut : ContDiffOn ℝ ∞ (cutoffProfile ε f c) U := hχ.smul hQ
  have hzero {z : ℝ × Point D} (hz : z ∈ polarDomain (Point D)) (hr : 5 * ε ≤ z.1) :
      cutoffProfile ε f c =ᶠ[𝓝 z] (fun _ => 0) := by
    have ho := (hP.inter (isOpen_lt continuous_const continuous_fst)).mem_nhds
      (show z ∈ polarDomain (Point D) ∩ {w : ℝ × Point D | 4 * ε < w.1} from
        ⟨hz, by change 4 * ε < z.1; linarith⟩)
    exact Filter.mem_of_superset ho fun w hw => cutoffProfile_eq_zero hε f c hw.1 hw.2.le
  refine ⟨?_, ?_, fun z hz hz' => cutoffProfile_eq_zero hε f c hz (by linarith)⟩
  · intro z hz
    by_cases hr : z.1 < 5 * ε
    · exact (hcut.contDiffAt (hU.mem_nhds ⟨⟨hz.1, hr⟩, hz.2⟩)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hzero hz (le_of_not_gt hr))).contDiffWithinAt
  · intro j z hz
    by_cases hr : z.1 < 5 * ε
    · have hzU : z ∈ U := ⟨⟨hz.1, hr⟩, hz.2⟩
      have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
      have h := norm_iteratedFDerivWithin_smul_le hχ hQ hU.uniqueDiffOn hzU hj
      simp_rw [iteratedFDerivWithin_of_isOpen _ hU hzU] at h
      refine h.trans (Finset.sum_le_sum fun i _ => ?_)
      have hcut' := hbA i ε hε (by linarith) z hz hr
      have hquot := radial_quotient_bound hΘ hf hb (fun θ hθ => ht θ hθ.1 hθ.2) (j - i) z hzU
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hcut' (Nat.cast_nonneg _)) hquot
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (by positivity)))
    · rw [((hzero hz (le_of_not_gt hr)).iteratedFDeriv ℝ j).eq_of_nhds]
      have hn (i : ℕ) : 0 ≤ (j.choose i : ℝ) * (A i * ε⁻¹ ^ i) * M (j - i + 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (by positivity))) (hM _)
      have hzer : ‖iteratedFDeriv ℝ j (fun _ : ℝ × Point D => (0 : V)) z‖ = 0 := by
        cases j <;> simp
      rw [hzer]
      exact Finset.sum_nonneg fun i _ => hn i

end BoundaryLayers.Series
