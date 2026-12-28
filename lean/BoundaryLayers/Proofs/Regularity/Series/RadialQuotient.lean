/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.RadialIntegral
public import BoundaryLayers.Proofs.Regularity.Series.RadialFTC
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Operator.Prod

/-! Bounds for the radial quotient for the series of cones. -/

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace BoundaryLayers.Series

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private def radialScale (t : ℝ) : (ℝ × E) →L[ℝ] ℝ × E :=
  (t • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

private theorem radialScale_apply (t : ℝ) (z : ℝ × E) :
    radialScale t z = (t * z.1, z.2) := rfl

private theorem norm_radialScale {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖radialScale (E := E) t‖ ≤ 1 := by
  refine (radialScale (E := E) t).opNorm_le_bound zero_le_one fun z => ?_
  rw [radialScale_apply, one_mul, Prod.norm_def, Prod.norm_def, max_le_iff]
  refine ⟨?_, le_max_right _ _⟩
  rw [norm_mul, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans (le_max_left _ _)

private theorem continuous_radialScale : Continuous (radialScale (E := E)) := by
  have h (t : ℝ) : radialScale (E := E) t =
      t • (ContinuousLinearMap.fst ℝ ℝ E).prod (0 : (ℝ × E) →L[ℝ] E) +
        (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E) := by
    ext z <;> simp [radialScale]
  rw [show radialScale (E := E) = _ from funext h]
  exact (continuous_id.smul (continuous_const (y := (ContinuousLinearMap.fst ℝ ℝ E).prod
    (0 : (ℝ × E) →L[ℝ] E)))).add continuous_const

/-- Dividing a smooth function by the radius after subtracting its constant trace costs one derivative. -/
public theorem radial_quotient_bound {A : Set E} (hA : IsOpen A) {R : ℝ}
    {f : ℝ × E → V} {c : V} {M : ℕ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 R ×ˢ A))
    (hb : ∀ j z, z ∈ Ioo 0 R ×ˢ A → ‖iteratedFDeriv ℝ j f z‖ ≤ M j)
    (hc : ∀ θ ∈ A, Tendsto (fun r : ℝ => f (r, θ)) (𝓝[>] 0) (𝓝 c))
    (j : ℕ) (z : ℝ × E) (hz : z ∈ Ioo 0 R ×ˢ A) :
    ‖iteratedFDeriv ℝ j (fun w : ℝ × E => w.1⁻¹ • (f w - c)) z‖ ≤ M (j + 1) := by
  let U := Ioo 0 R ×ˢ A
  have hU : IsOpen U := isOpen_Ioo.prod hA
  let g (w : ℝ × E) := fderiv ℝ f w (1, 0)
  have hg : ContDiffOn ℝ ∞ g U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hgb (i : ℕ) (w : ℝ × E) (hw : w ∈ U) :
      ‖iteratedFDeriv ℝ i g w‖ ≤ M (i + 1) := by
    have hdiff : ContDiffAt ℝ ∞ (fderiv ℝ f) w :=
      (hf.fderiv_of_isOpen hU (by simp)).contDiffAt (hU.mem_nhds hw)
    have hle : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
    refine (norm_iteratedFDeriv_clm_apply_const (c := (1, 0)) hdiff hle).trans ?_
    simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul,
      norm_iteratedFDeriv_fderiv] using hb (i + 1) w hw
  have hmap {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : MapsTo (radialScale t) U U := by
    intro w hw
    rw [radialScale_apply]
    have hw' : 0 < w.1 ∧ w.1 < R := hw.1
    exact ⟨⟨mul_pos ht.1 hw'.1, (mul_le_of_le_one_left hw'.1.le ht.2.le).trans_lt hw'.2⟩, hw.2⟩
  let F (w : ℝ × E) (t : ℝ) := g (radialScale t w)
  have hcomp (i : ℕ) {w : ℝ × E} (hw : w ∈ U) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      iteratedFDeriv ℝ i (F · t) w =
        (iteratedFDeriv ℝ i g (radialScale t w)).compContinuousLinearMap (fun _ => radialScale t) := by
    have hpre : IsOpen (radialScale t ⁻¹' U) := hU.preimage (radialScale t).continuous
    have hmem := hmap ht hw
    have hle : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
    have h := (radialScale t).iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hpre.uniqueDiffOn hmem hle
    rwa [iteratedFDerivWithin_of_isOpen i hpre hmem, iteratedFDerivWithin_of_isOpen i hU hmem] at h
  have hbound (i : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (w : ℝ × E) (hw : w ∈ U) :
      ‖iteratedFDeriv ℝ i (F · t) w‖ ≤ M (i + 1) := by
    rw [hcomp i hw ht]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_radialScale ht)))
      |>.trans (hgb i _ (hmap ht hw))
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hae : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hmeas (i : ℕ) (w : ℝ × E) (hw : w ∈ U) :
      AEStronglyMeasurable (fun t => iteratedFDeriv ℝ i (F · t) w) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    have hle : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
    have hsc : Continuous (fun t : ℝ => radialScale t w) :=
      continuous_radialScale.clm_apply continuous_const
    have hd := (ContinuousOn.continuousOn_iteratedFDeriv hg hU hle).comp hsc.continuousOn
      (fun t ht => hmap ht hw)
    let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin i => ℝ × E) (fun _ : Fin i => ℝ × E) V
    have hL : Continuous (fun t : ℝ => L (fun _ => radialScale (E := E) t)) :=
      L.coe_continuous.comp (continuous_pi fun _ => continuous_radialScale)
    exact (hL.continuousOn.clm_apply hd).congr (fun t ht => hcomp i hw ht)
  have hidentity (w : ℝ × E) (hw : w ∈ U) :
      w.1⁻¹ • (f w - c) = ∫ t, F w t ∂μ := by
    let ψ (r : ℝ) := if r = 0 then c else f (r, w.2)
    have hw' : 0 < w.1 ∧ w.1 < R := hw.1
    have hψ (r : ℝ) (hr : 0 < r) (hr' : r < R) :
        HasDerivAt ψ (g (r, w.2)) r := by
      have hmem : (r, w.2) ∈ U := ⟨⟨hr, hr'⟩, hw.2⟩
      have hdiff : DifferentiableAt ℝ f (r, w.2) :=
        (hf.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
      have hline : HasDerivAt (fun u : ℝ => (u, w.2)) (1, 0) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r w.2)
      have heq : ψ =ᶠ[𝓝 r] fun u => f (u, w.2) :=
        Filter.mem_of_superset (lt_mem_nhds hr) fun u hu => ite_eq_right (mem_Ioi.mp hu).ne'
      exact (hdiff.hasFDerivAt.comp_hasDerivAt r hline).congr_of_eventuallyEq heq
    have hc0 : ContinuousWithinAt ψ (Icc 0 w.1) 0 := by
      have hψ0 : ContinuousWithinAt ψ (Ioi 0) 0 := by
        show Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0))
        rw [show ψ 0 = c from ite_eq_left rfl]
        exact (hc w.2 hw.2).congr' (Filter.mem_of_superset self_mem_nhdsWithin
          fun r (hr : r ∈ Ioi (0 : ℝ)) => (ite_eq_right (mem_Ioi.mp hr).ne').symm)
      apply continuousWithinAt_sdiff_self.mp
      exact hψ0.mono fun r hr => lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)
    have hψc : ContinuousOn ψ (Icc 0 w.1) := by
      intro r hr
      rcases hr.1.eq_or_lt with h | h
      · exact h ▸ hc0
      · exact (hψ r h (hr.2.trans_lt hw'.2)).continuousAt.continuousWithinAt
    have hlineG : ContinuousOn (fun r => g (r, w.2)) (Ioo 0 w.1) :=
      hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => ⟨⟨hr.1, hr.2.trans hw'.2⟩, hw.2⟩)
    have h := quotient_eq_integral hw'.1 hψc hlineG
      (fun r (hr : r ∈ Ioo 0 w.1) => by
        simpa only [norm_iteratedFDeriv_zero] using hgb 0 (r, w.2) ⟨⟨hr.1, hr.2.trans hw'.2⟩, hw.2⟩)
      (fun r (hr : r ∈ Ioo 0 w.1) => hψ r hr.1 (hr.2.trans hw'.2))
    simpa only [ψ, ite_eq_left rfl, ite_eq_right hw'.1.ne', F, radialScale_apply, μ] using h
  have hjet := iteratedFDeriv_integral (μ := μ) hU F (fun i => M (i + 1))
    (hae.mono fun t ht => (hg.comp_continuousLinearMap (radialScale t)).mono (hmap ht))
    hmeas (fun i => hae.mono fun _ ht => hbound i ht) j z hz
  have heq : (fun w : ℝ × E => w.1⁻¹ • (f w - c)) =ᶠ[𝓝 z] (fun w => ∫ t, F w t ∂μ) :=
    Filter.mem_of_superset (hU.mem_nhds hz) fun _ hw => hidentity _ hw
  rw [((heq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds), hjet]
  have hh := norm_integral_le_of_norm_le_const (μ := μ)
    (hae.mono fun _ ht => hbound j ht z hz)
  simpa [μ, Measure.real, measurableSet_Ioo] using hh

end BoundaryLayers.Series
