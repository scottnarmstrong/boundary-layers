/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Geometry
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The one-dimensional FTC step for the graph proof of SLN L13641–13665. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers

private theorem compact_line {d : ℕ} {f : Point d → ℝ}
    (hf : HasCompactSupport f) (q : Point d) (i : Fin d) :
    HasCompactSupport (fun t : ℝ => f (q + t • basis i)) := by
  have hnorm : ‖basis i‖ = 1 := by simp [basis]
  have he : Isometry (fun t : ℝ => q + t • basis i) := by
    intro a b
    rw [edist_dist, edist_dist, dist_add_left, dist_eq_norm, dist_eq_norm, ← sub_smul,
      norm_smul, hnorm, mul_one]
  exact hf.comp_isClosedEmbedding he.isClosedEmbedding

private theorem deriv_coord_line {d : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (q : Point d) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (q + s • basis i))
      (fderiv ℝ f (q + t • basis i) (basis i)) t := by
  have hl : HasDerivAt (fun s : ℝ => q + s • basis i) (basis i) t := by
    simpa using ((hasDerivAt_id t).smul_const (basis i)).const_add q
  exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hl

/-- The tangential derivative term has no endpoint contribution on the whole line. -/
public theorem integral_coordinate_derivative {d : ℕ} {f : Point d → ℝ}
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (i : Fin d) :
    (∫ x, fderiv ℝ f x (basis i)) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e : (ℝ × (Fin k → ℝ)) ≃ᵐ Point (k + 1) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))
    have he : MeasurePreserving e :=
      (PiLp.volume_preserving_toLp (Fin (k + 1))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm
    have hline (t : ℝ) (y : Fin k → ℝ) : e (t, y) = e (0, y) + t • basis i := by
      ext j
      change i.insertNth (α := fun _ => ℝ) t y j =
        i.insertNth (α := fun _ => ℝ) 0 y j + t * basis i j
      rcases i.eq_self_or_eq_succAbove j with rfl | ⟨l, rfl⟩
      · simp [basis]
      · simp [basis, Fin.succAbove_ne]
    have hcon := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := basis i))
    have hint := hcon.integrable_of_hasCompactSupport (μ := volume) (hk.fderiv_apply ℝ (basis i))
    have hp := (he.integrable_comp_emb e.measurableEmbedding).2 hint
    rw [← he.integral_comp e.measurableEmbedding, Measure.volume_eq_prod]
    exact integral_prod_symm _ hp |>.trans (by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun y => by
        change (∫ t, fderiv ℝ f (e (t, y)) (basis i)) = 0
        rw [show (fun t => fderiv ℝ f (e (t, y)) (basis i)) =
          (fun t => fderiv ℝ f (e (0, y) + t • basis i) (basis i)) from
            funext fun t => congrArg (fun x => fderiv ℝ f x (basis i)) (hline t y)]
        have hd := deriv_coord_line hf (e (0, y)) i
        have hc := compact_line hk (e (0, y)) i
        refine integral_eq_zero_of_hasDerivAt_of_integrable hd ?_ ?_
        · have hl : Continuous (fun t : ℝ => t • basis i) :=
            continuous_id.smul continuous_const
          apply (hcon.comp (continuous_const.add hl)).integrable_of_hasCompactSupport
          convert hc.deriv using 1
          ext t
          exact ((hd t).deriv).symm
        · exact (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
            |>.integrable_of_hasCompactSupport hc)

/-- The inward vertical derivative gives the negative of the bottom trace. -/
theorem integral_inward_derivative {k : ℕ} {Q : Point k × ℝ → ℝ}
    (hQ : ContDiff ℝ 1 Q) (hk : HasCompactSupport Q) :
    (∫ p, fderiv ℝ Q p (0, 1) ∂((volume : Measure (Point k)).prod
      (volume.restrict (Ioi (0 : ℝ))))) = -(∫ z, Q (z, 0)) := by
  have hi : Integrable (fun p => fderiv ℝ Q p (0, 1)) (volume : Measure (Point k × ℝ)) :=
    Continuous.integrable_of_hasCompactSupport
      ((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hk.fderiv_apply ℝ (0, 1))
  have hr : Integrable (fun p => fderiv ℝ Q p (0, 1))
      ((volume : Measure (Point k)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Point k))),
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi.integrableOn
  rw [integral_prod _ hr, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have he : Isometry (fun t : ℝ => (z, t)) := by
      intro a b
      simp [Prod.edist_eq]
    have hc := hk.comp_isClosedEmbedding he.isClosedEmbedding
    have hs : ContDiff ℝ 1 (fun t : ℝ => Q (z, t)) :=
      hQ.comp (contDiff_const.prodMk contDiff_id)
    convert hc.integral_Ioi_deriv_eq hs 0 using 2
    ext t
    have ht : HasDerivAt (fun s : ℝ => (z, s)) (0, 1) t := by
      simpa using (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    exact (((hQ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t ht).deriv.symm

private theorem integral_tangent_derivative {k : ℕ} {F : Point k × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hk : HasCompactSupport F) (w : Point k) :
    (∫ p, fderiv ℝ F p (w, 0) ∂((volume : Measure (Point k)).prod
      (volume.restrict (Ioi (0 : ℝ))))) = 0 := by
  have hi : Integrable (fun p => fderiv ℝ F p (w, 0)) (volume : Measure (Point k × ℝ)) :=
    Continuous.integrable_of_hasCompactSupport
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hk.fderiv_apply ℝ _)
  have hr : Integrable (fun p => fderiv ℝ F p (w, 0))
      ((volume : Measure (Point k)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Point k))),
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi.integrableOn
  rw [integral_prod_symm _ hr]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun t => by
    let I : Point k →L[ℝ] Point k × ℝ :=
      (ContinuousLinearMap.id ℝ (Point k)).prod 0
    have he : Isometry (fun z : Point k => (z, t)) := by
      intro a b
      simp [Prod.edist_eq]
    have hc := hk.comp_isClosedEmbedding he.isClosedEmbedding
    have hs : ContDiff ℝ 1 (fun z : Point k => F (z, t)) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    have hd (z : Point k) : fderiv ℝ (fun z : Point k => F (z, t)) z =
        (fderiv ℝ F (z, t)).comp I := by
      have hm : HasFDerivAt (fun z : Point k => (z, t)) I z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
      exact (((hF.differentiable one_ne_zero _).hasFDerivAt).comp z hm).fderiv
    simp_rw [show ∀ z, fderiv ℝ F (z, t) (w, 0) =
        fderiv ℝ (fun z : Point k => F (z, t)) z w from fun z => by rw [hd]; rfl]
    have hsum (z : Point k) :
        fderiv ℝ (fun z : Point k => F (z, t)) z w =
          ∑ i, fderiv ℝ (fun z : Point k => F (z, t)) z
            ((EuclideanSpace.basisFun (Fin k) ℝ).repr w i •
              EuclideanSpace.basisFun (Fin k) ℝ i) := by
      rw [← map_sum, OrthonormalBasis.sum_repr]
    simp_rw [hsum]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      simp only [map_smul]
      rw [integral_smul]
      rw [EuclideanSpace.basisFun_apply]
      have hi' : (∫ x, fderiv ℝ (fun z : Point k => F (z, t)) x (basis i)) = 0 :=
        integral_coordinate_derivative hs hc i
      unfold basis at hi'
      rw [hi', smul_zero]
    · intro i _
      exact Continuous.integrable_of_hasCompactSupport
        ((hs.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ _)

/-- The vertical shift sends the flat half-space to the epigraph of the height. -/
private def heightShift {k : ℕ} (h : Point k → ℝ) (hh : Continuous h) :
    (Point k × ℝ) ≃ₜ (Point k × ℝ) where
  toFun p := (p.1, p.2 + h p.1)
  invFun p := (p.1, p.2 - h p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hh.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hh.comp continuous_fst))

/-- FTC in the inward height, with the tangential correction from the graph slope. -/
public theorem integral_graph_directional {k : ℕ} {F : Point k × ℝ → ℝ} {h : Point k → ℝ}
    (hF : ContDiff ℝ 1 F) (hk : HasCompactSupport F) (hh : ContDiff ℝ ∞ h)
    (w : Point k) (v : ℝ) :
    (∫ p in {p : Point k × ℝ | h p.1 < p.2}, fderiv ℝ F p (w, v)) =
      ∫ z, (fderiv ℝ h z w - v) * F (z, h z) := by
  let e := heightShift h hh.continuous
  let μ := (volume : Measure (Point k)).prod (volume.restrict (Ioi (0 : ℝ)))
  let E := {p : Point k × ℝ | h p.1 < p.2}
  have he : MeasurePreserving e (volume : Measure (Point k × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).skew_product
      (continuous_snd.add (hh.continuous.comp continuous_fst)).measurable
      (Eventually.of_forall fun z => (measurePreserving_add_right volume (h z)).map_eq)
  have hE : IsOpen E := isOpen_lt (hh.continuous.comp continuous_fst) continuous_snd
  have hpre : e ⁻¹' E = univ ×ˢ Ioi 0 := by
    ext p
    change h p.1 < p.2 + h p.1 ↔ True ∧ 0 < p.2
    simp
  have hem : MeasurePreserving e μ (volume.restrict E) := by
    simpa only [μ, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      using he.restrict_preimage hE.measurableSet
  let G := F ∘ e
  let c := fun z => fderiv ℝ h z w - v
  let Q := fun p : Point k × ℝ => c p.1 * G p
  have heC : ContDiff ℝ 1 e :=
    contDiff_fst.prodMk (contDiff_snd.add ((hh.of_le (by simp)).comp contDiff_fst))
  have hGC : ContDiff ℝ 1 G := hF.comp heC
  have hGK : HasCompactSupport G := hk.comp_isClosedEmbedding e.isClosedEmbedding
  have hQC : ContDiff ℝ 1 Q :=
    (((hh.fderiv_right (by simp)).clm_apply contDiff_const).sub contDiff_const).comp
      contDiff_fst |>.mul hGC
  have hQK : HasCompactSupport Q := hGK.mono fun p hp hc => hp (by simp [Q, hc])
  have hder (p : Point k × ℝ) :
      fderiv ℝ F (e p) (w, v) = fderiv ℝ G p (w, 0) - fderiv ℝ Q p (0, 1) := by
    have hde : HasFDerivAt e ((ContinuousLinearMap.fst ℝ _ _).prod
        (ContinuousLinearMap.snd ℝ _ _ + (fderiv ℝ h p.1).comp (ContinuousLinearMap.fst ℝ _ _))) p :=
      (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.prodMk
        ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.add
          (((hh.differentiable (by simp) _).hasFDerivAt).comp p
            (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt))
    have hGd := ((hF.differentiable one_ne_zero _).hasFDerivAt).comp p hde
    have hc : DifferentiableAt ℝ (fun p : Point k × ℝ => c p.1) p :=
      ((((hh.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).sub
        contDiff_const).comp contDiff_fst).differentiable one_ne_zero p
    change fderiv ℝ F (e p) (w, v) =
      fderiv ℝ G p (w, 0) - fderiv ℝ ((fun p => c p.1) * G) p (0, 1)
    rw [fderiv_mul hc hGd.differentiableAt, hGd.fderiv]
    have hcz : fderiv ℝ (fun p : Point k × ℝ => c p.1) p (0, 1) = 0 := by
      have hcd : DifferentiableAt ℝ c p.1 :=
        (((hh.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).sub
          contDiff_const).differentiable one_ne_zero p.1
      have hd' := hcd.hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ (Point k) ℝ).hasFDerivAt
      change fderiv ℝ (c ∘ Prod.fst) p (0, 1) = 0
      rw [show fderiv ℝ (c ∘ Prod.fst) p = (fderiv ℝ c p.1).comp
        (ContinuousLinearMap.fst ℝ (Point k) ℝ) from hd'.fderiv]
      exact map_zero (fderiv ℝ c p.1)

    simp only [add_apply, smul_apply, smul_eq_mul, hcz,
      mul_zero, add_zero]
    change fderiv ℝ F (e p) (w, v) =
      fderiv ℝ F (e p) (w, 0 + fderiv ℝ h p.1 w) -
        c p.1 * fderiv ℝ F (e p) (0, 1 + fderiv ℝ h p.1 0)
    rw [map_zero, add_zero, zero_add, ← smul_eq_mul (a := c p.1), ← map_smul, ← map_sub]
    congr 1
    simp [c]
  have hint {J : Point k × ℝ → ℝ} (hj : ContDiff ℝ 1 J) (hjk : HasCompactSupport J)
      (b : Point k × ℝ) : Integrable (fun p => fderiv ℝ J p b) μ := by
    have H := Continuous.integrable_of_hasCompactSupport (μ := volume)
      ((hj.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := b))) (hjk.fderiv_apply ℝ b)
    rw [show μ = volume.restrict (univ ×ˢ Ioi 0) by
      change volume.prod (volume.restrict (Ioi (0 : ℝ))) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
    exact H.integrableOn
  rw [← hem.integral_comp e.measurableEmbedding]
  change (∫ p, fderiv ℝ F (e p) (w, v) ∂μ) = _
  simp_rw [hder]
  rw [integral_sub (hint hGC hGK (w, 0)) (hint hQC hQK (0, 1)),
    integral_tangent_derivative hGC hGK w, integral_inward_derivative hQC hQK]
  simp [Q, G, e, heightShift, c]

end BoundaryLayers
