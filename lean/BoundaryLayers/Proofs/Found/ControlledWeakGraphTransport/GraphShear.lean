/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Shared
public import BoundaryLayers.Statements.Found.Class
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Graph coordinates from SLN L6240–6261 and the scaled change of coordinates
in SLN L6336–6358. The shear acts by translation on each normal line. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

variable {q : ℕ}

private def splitLast : Point (q + 1) ≃ₗᵢ[ℝ] WithLp 2 (Point q × ℝ) where
  toFun x := WithLp.toLp 2 (vec (Fin.init x.ofLp), x (Fin.last q))
  invFun y := vec (Fin.snoc y.ofLp.1.ofLp y.ofLp.2)
  left_inv x := by
    ext i
    exact congrFun (Fin.snoc_init_self x.ofLp) i
  right_inv y := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i
      change Fin.snoc (α := fun _ => ℝ) y.ofLp.1.ofLp y.ofLp.2 i.castSucc = _
      exact Fin.snoc_castSucc _ _ _
    · change Fin.snoc (α := fun _ => ℝ) y.ofLp.1.ofLp y.ofLp.2 (Fin.last q) = _
      exact Fin.snoc_last _ _
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by
    apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    rfl

private def splitHomeo : Point (q + 1) ≃ₜ Point q × ℝ :=
  splitLast.toHomeomorph.trans (WithLp.homeomorphProd 2 (Point q) ℝ)

private theorem splitHomeo_measure : MeasurePreserving (splitHomeo (q := q)) volume volume :=
  (WithLp.volume_preserving_ofLp _ _).comp splitLast.measurePreserving

private def verticalShear (g : Point q → ℝ) (hg : Continuous g) : (Point q × ℝ) ≃ₜ Point q × ℝ where
  toFun x := (x.1, x.2 + g x.1)
  invFun x := (x.1, x.2 - g x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

private theorem verticalShear_measure (g : Point q → ℝ) (hg : Continuous g) :
    MeasurePreserving (verticalShear g hg) volume volume := by
  refine ⟨(verticalShear g hg).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (verticalShear g hg).continuous.measurable hs,
    Measure.volume_eq_prod, Measure.prod_apply (hs.preimage (verticalShear g hg).continuous.measurable),
    Measure.prod_apply hs]
  apply lintegral_congr
  intro z
  change volume ((fun t : ℝ => t + g z) ⁻¹' ((fun t : ℝ => (z, t)) ⁻¹' s)) =
    volume ((fun t : ℝ => (z, t)) ⁻¹' s)
  rw [← Measure.map_apply (by fun_prop)
    (hs.preimage (by fun_prop : Measurable (fun t : ℝ => (z, t)))),
    map_add_right_eq_self]

private def tangentProj : Point (q + 1) →L[ℝ] Point q :=
  (WithLp.fstL 2 ℝ (Point q) ℝ).comp splitLast.toContinuousLinearEquiv.toContinuousLinearMap

private def lastVector : Point (q + 1) := basis (Fin.last q)

private theorem tangentProj_lastVector : tangentProj (lastVector (q := q)) = 0 := by
  ext i
  change (PiLp.single 2 (β := fun _ : Fin (q + 1) => ℝ) (Fin.last q) 1).ofLp i.castSucc = 0
  rw [PiLp.single_apply, ite_eq_right (Fin.castSucc_ne_last i)]

private theorem lastVector_norm : ‖lastVector (q := q)‖ = 1 := by
  simp [lastVector, basis, PiLp.norm_single]

private theorem tangentProj_norm : ‖(tangentProj : Point (q + 1) →L[ℝ] Point q)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(splitLast x).fst‖ ≤ 1 * ‖x‖
  simpa only [one_mul, LinearIsometryEquiv.norm_map] using WithLp.norm_fst_le (p := 2) (Point q) (splitLast x)

private def euclideanShear (g : Point q → ℝ) (hg : Continuous g) : Point (q + 1) ≃ₜ Point (q + 1) :=
  (splitHomeo.trans (verticalShear g hg)).trans splitHomeo.symm

private theorem euclideanShear_apply (g : Point q → ℝ) (hg : Continuous g) (x : Point (q + 1)) :
    euclideanShear g hg x = x + g (tangentProj x) • lastVector := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => ℝ) (Fin.init x.ofLp) (x (Fin.last q) + g (tangentProj x))
        (Fin.last q) = _
    simp [Fin.snoc_last, lastVector, basis]
  · change Fin.snoc (α := fun _ => ℝ) (Fin.init x.ofLp) (x (Fin.last q) + g (tangentProj x))
        j.castSucc = _
    simp [Fin.snoc_castSucc, Fin.init, lastVector, basis, Fin.castSucc_ne_last]

private theorem euclideanShear_symm_apply (g : Point q → ℝ) (hg : Continuous g) (x : Point (q + 1)) :
    (euclideanShear g hg).symm x = x - g (tangentProj x) • lastVector := by
  apply (euclideanShear g hg).injective
  rw [Homeomorph.apply_symm_apply, euclideanShear_apply]
  simp [map_sub, map_smul, tangentProj_lastVector]

private theorem euclideanShear_measure (g : Point q → ℝ) (hg : Continuous g) :
    MeasurePreserving (euclideanShear g hg) volume volume := by
  have hb := MeasurePreserving.symm (splitHomeo (q := q)).toMeasurableEquiv splitHomeo_measure
  exact hb.comp ((verticalShear_measure g hg).comp splitHomeo_measure)

private def scaling (a : ℝ) (ha : a ≠ 0) : Point (q + 1) ≃ₜ Point (q + 1) where
  toFun z := a • z
  invFun x := a⁻¹ • x
  left_inv z := by simp [smul_smul, ha]
  right_inv x := by simp [smul_smul, ha]
  continuous_toFun := continuous_id.const_smul a
  continuous_invFun := continuous_id.const_smul a⁻¹

private def shearChart (a : ℝ) (ha : a ≠ 0) (b : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) (g : Point q → ℝ) (hg : Continuous g) :
    Point (q + 1) ≃ₜ Point (q + 1) :=
  ((((euclideanShear g hg).trans R.toHomeomorph).trans (scaling a ha))).trans
    (Homeomorph.addLeft b)

private theorem shearChart_apply (a : ℝ) (ha : a ≠ 0) (b : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) (g : Point q → ℝ) (hg : Continuous g)
    (x : Point (q + 1)) :
    shearChart a ha b R g hg x = b + a • R (x + g (tangentProj x) • lastVector) := by
  change b + a • R (euclideanShear g hg x) = _
  rw [euclideanShear_apply]

private theorem shearChart_symm_apply (a : ℝ) (ha : a ≠ 0) (b : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) (g : Point q → ℝ) (hg : Continuous g)
    (x : Point (q + 1)) :
    (shearChart a ha b R g hg).symm x =
      a⁻¹ • R.symm (x - b) - g (tangentProj (a⁻¹ • R.symm (x - b))) • lastVector := by
  change (euclideanShear g hg).symm (R.symm (a⁻¹ • (-b + x))) = _
  rw [euclideanShear_symm_apply, map_smul, sub_eq_add_neg x, add_comm (-b)]

private theorem shearChart_measure (a : ℝ) (ha : 0 < a) (b : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) (g : Point q → ℝ) (hg : Continuous g) :
    ∀ S : Set (Point (q + 1)), MeasurableSet S →
      Measure.map (shearChart a ha.ne' b R g hg) (volume.restrict S) =
        ENNReal.ofReal (a⁻¹ ^ (q + 1)) • volume.restrict ((shearChart a ha.ne' b R g hg) '' S) := by
  let e := shearChart a ha.ne' b R g hg
  have hmap : Measure.map e volume = ENNReal.ofReal (a⁻¹ ^ (q + 1)) • volume := by
    have hm : Measurable (fun x : Point (q + 1) => a • x) := by fun_prop
    have htrans : Measurable (fun x : Point (q + 1) => b + x) := by fun_prop
    have heq : (e : Point (q + 1) → Point (q + 1)) =
        (fun x => b + x) ∘ (fun x => a • x) ∘ (R ∘ euclideanShear g hg) := rfl
    rw [heq, ← Measure.map_map htrans (hm.comp (R.measurePreserving.measurable.comp
      (euclideanShear_measure g hg).measurable)),
      ← Measure.map_map hm (R.measurePreserving.measurable.comp
        (euclideanShear_measure g hg).measurable),
      (R.measurePreserving.comp (euclideanShear_measure g hg)).map_eq,
      Measure.map_addHaar_smul volume ha.ne', Measure.map_smul _ htrans.aemeasurable,
      (measurePreserving_add_left volume b).map_eq]
    simp [abs_of_pos (pow_pos ha _), inv_pow]
  intro S hS
  change Measure.map e (volume.restrict S) = _ • volume.restrict (e '' S)
  have he : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hr := Measure.restrict_map (μ := volume) he.measurable (he.measurableSet_image.mpr hS)
  rw [e.injective.preimage_image] at hr
  rw [← hr, hmap, Measure.restrict_smul]

private theorem shearChart_smooth (a : ℝ) (ha : a ≠ 0) (b : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) {g : Point q → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (shearChart a ha b R g hg.continuous : Point (q + 1) → Point (q + 1)) ∧
    ContDiff ℝ ∞ ((shearChart a ha b R g hg.continuous).symm : Point (q + 1) → Point (q + 1)) := by
  rw [show (shearChart a ha b R g hg.continuous : Point (q + 1) → Point (q + 1)) = _ from
    funext (shearChart_apply a ha b R g hg.continuous),
    show ((shearChart a ha b R g hg.continuous).symm : Point (q + 1) → Point (q + 1)) = _ from
      funext (shearChart_symm_apply a ha b R g hg.continuous)]
  have hi : ContDiff ℝ ∞ (fun x => a⁻¹ • R.symm (x - b)) :=
    (R.symm.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _
  exact ⟨contDiff_const.add
    ((R.contDiff.comp (contDiff_id.add ((hg.comp tangentProj.contDiff).smul
      contDiff_const))).const_smul _),
    hi.sub ((hg.comp (tangentProj.contDiff.comp hi)).smul contDiff_const)⟩

private theorem shearChart_hasFDerivAt (a : ℝ) (ha : a ≠ 0) (b z : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) {g : Point q → ℝ} (hg : ContDiff ℝ ∞ g) :
    HasFDerivAt (shearChart a ha b R g hg.continuous : Point (q + 1) → Point (q + 1))
      (a • R.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ _ +
          ((fderiv ℝ g (tangentProj z)).comp tangentProj).smulRight lastVector)) z := by
  rw [show (shearChart a ha b R g hg.continuous : Point (q + 1) → Point (q + 1)) = _ from
    funext (shearChart_apply a ha b R g hg.continuous)]
  have hg' := (hg.differentiable (by simp) (tangentProj z)).hasFDerivAt.comp z
    tangentProj.hasFDerivAt
  have hv := hasFDerivAt_id z |>.add (hg'.smul_const (lastVector (q := q)))
  have hR := R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z hv
  exact (hR.const_smul a).const_add b

private theorem divergence_shear_column {L : Point (q + 1) →L[ℝ] Point q}
    {v w : Point (q + 1)} (hLv : L v = 0) {p : Point q} {f : Point q → ℝ}
    (hf : Differentiable ℝ f) (x : Point (q + 1)) :
    ∑ j, derivCoord j (fun y => (w + f (L y + p) • v) j) x = 0 := by
  let D := (fderiv ℝ f (L x + p)).comp L
  have hx := (hf (L x + p)).hasFDerivAt.comp x (L.hasFDerivAt.add_const p)
  have hj (j : Fin (q + 1)) :
      derivCoord j (fun y => (w + f (L y + p) • v) j) x = v j * D (basis j) := by
    have hd := (hx.const_mul (v j)).const_add (w j)
    change derivCoord j (fun y => w j + f (L y + p) * v j) x = _
    simpa [derivCoord, D, Function.comp_def, mul_comm] using
      congrArg (fun F : Point (q + 1) →L[ℝ] ℝ => F (basis j)) hd.fderiv
  have hv : (∑ j, v j • basis j) = v := by
    simpa [basis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin (q + 1)) ℝ).sum_repr v
  simp_rw [hj, ← smul_eq_mul, ← map_smul]
  rw [← map_sum, hv]
  simp [D, hLv]

private theorem shearChart_div (a : ℝ) (ha : a ≠ 0) (b : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) {g : Point q → ℝ} (hg : ContDiff ℝ ∞ g) :
    let e := shearChart a ha b R g hg.continuous
    ∀ i x, ∑ j, derivCoord j (fun y => derivCoord i e (e.symm y) j) x = 0 := by
  let e := shearChart a ha b R g hg.continuous
  change ∀ i x, ∑ j, derivCoord j (fun y => derivCoord i e (e.symm y) j) x = 0
  intro i x
  let L := a⁻¹ • tangentProj.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let v := a • R (lastVector (q := q))
  let w := a • R (basis i)
  let f := fun z : Point q => fderiv ℝ g z (tangentProj (basis i))
  have hLv : L v = 0 := by
    change a⁻¹ • tangentProj (R.symm (a • R lastVector)) = 0
    simp [map_smul, tangentProj_lastVector]
  have hf : Differentiable ℝ f :=
    ((ContinuousLinearMap.apply ℝ ℝ (tangentProj (basis i))).contDiff.comp
      (hg.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω)))).differentiable (by simp)
  have hp (y : Point (q + 1)) : tangentProj (e.symm y) = L y - L b := by
    simp [e, L, shearChart_symm_apply, map_sub, map_smul, tangentProj_lastVector, smul_sub]
  have hfield (j : Fin (q + 1)) (y : Point (q + 1)) :
      derivCoord i e (e.symm y) j = (w + f (L y + (-L b)) • v) j := by
    unfold derivCoord
    rw [(shearChart_hasFDerivAt a ha b (e.symm y) R hg).fderiv]
    change (a • R (basis i + (fderiv ℝ g (tangentProj (e.symm y))
      (tangentProj (basis i))) • lastVector)) j = _
    rw [hp]
    simp only [v, w, f, map_add, map_smul, smul_add, ← sub_eq_add_neg]
    rw [smul_comm]
  have hfun (j : Fin (q + 1)) : (fun y => derivCoord i e (e.symm y) j) =
      (fun y => (w + f (L y + (-L b)) • v) j) := funext (hfield j)
  simp_rw [hfun]
  exact divergence_shear_column hLv hf x

private theorem norm_iteratedFDeriv_id_pos (j : ℕ) (hj : 0 < j) (x : Point (q + 1)) :
    ‖iteratedFDeriv ℝ j id x‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [← norm_iteratedFDeriv_fderiv]
  rw [show fderiv ℝ (id : Point (q + 1) → Point (q + 1)) =
    (fun _ => ContinuousLinearMap.id ℝ (Point (q + 1))) from funext fun _ => fderiv_id]
  cases n with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ n => simp [iteratedFDeriv_succ_const]

private theorem shear_chart_core_bound {g : Point q → ℝ} (hg : ContDiff ℝ ∞ g)
    {J : ℕ → ℝ} (hJ : ∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ J j)
    (j : ℕ) (hj : 0 < j) (x : Point (q + 1)) :
    ‖iteratedFDeriv ℝ j (euclideanShear g hg.continuous) x‖ ≤ 1 + J j ∧
    ‖iteratedFDeriv ℝ j (euclideanShear g hg.continuous).symm x‖ ≤ 1 + J j := by
  let f := g ∘ (tangentProj : Point (q + 1) →L[ℝ] Point q)
  let v := lastVector (q := q)
  have hf : ContDiff ℝ ∞ f := hg.comp tangentProj.contDiff
  have hm : ‖iteratedFDeriv ℝ j (fun x => f x • v) x‖ ≤ J j := by
    rw [iteratedFDeriv_smul_const_apply (hf.contDiffAt.of_le (by simp))]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hv : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro r
      simp [v, norm_smul, lastVector_norm]
    have hcomp : ‖iteratedFDeriv ℝ j f x‖ ≤ J j := by
      rw [show f = g ∘ tangentProj from rfl, tangentProj.iteratedFDeriv_comp_right hg x (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hJ j (tangentProj x))
      exact pow_le_one₀ (norm_nonneg _) tangentProj_norm
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hcomp
  rw [show (euclideanShear g hg.continuous : Point (q + 1) → Point (q + 1)) = _ from
    funext (euclideanShear_apply g hg.continuous),
    show ((euclideanShear g hg.continuous).symm : Point (q + 1) → Point (q + 1)) = _ from
      funext (euclideanShear_symm_apply g hg.continuous)]
  have hid : ContDiff ℝ j (id : Point (q + 1) → Point (q + 1)) := contDiff_id
  have hfv : ContDiff ℝ j (fun x => f x • v) := (hf.smul contDiff_const).of_le (by simp)
  constructor
  · change ‖iteratedFDeriv ℝ j (id + fun x => f x • v) x‖ ≤ 1 + J j
    rw [iteratedFDeriv_add hid hfv]
    exact (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_id_pos j hj x) hm)
  · change ‖iteratedFDeriv ℝ j (id - fun x => f x • v) x‖ ≤ 1 + J j
    rw [iteratedFDeriv_sub hid hfv]
    exact (norm_sub_le _ _).trans (add_le_add (norm_iteratedFDeriv_id_pos j hj x) hm)

private theorem shearChart_bounds (a : ℝ) (ha : 0 < a) (b : Point (q + 1))
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) {g : Point q → ℝ} (hg : ContDiff ℝ ∞ g)
    {J : ℕ → ℝ} (hJ : ∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ J j) :
    let e := shearChart a ha.ne' b R g hg.continuous
    ∀ j : ℕ, 0 < j → ∀ x : Point (q + 1),
      ‖iteratedFDeriv ℝ j e x‖ ≤ (1 + J j) * a ∧
      a ^ j * ‖iteratedFDeriv ℝ j e.symm x‖ ≤ 1 + J j := by
  let e := shearChart a ha.ne' b R g hg.continuous
  let s := euclideanShear g hg.continuous
  change ∀ j : ℕ, 0 < j → ∀ x : Point (q + 1),
    ‖iteratedFDeriv ℝ j e x‖ ≤ (1 + J j) * a ∧
    a ^ j * ‖iteratedFDeriv ℝ j e.symm x‖ ≤ 1 + J j
  intro j hj x
  have hs : ContDiff ℝ ∞ (s : Point (q + 1) → Point (q + 1)) := by
    rw [show (s : Point (q + 1) → Point (q + 1)) = _ from funext (euclideanShear_apply g hg.continuous)]
    exact contDiff_id.add ((hg.comp tangentProj.contDiff).smul contDiff_const)
  have hS : ContDiff ℝ ∞ (s.symm : Point (q + 1) → Point (q + 1)) := by
    rw [show (s.symm : Point (q + 1) → Point (q + 1)) = _ from funext (euclideanShear_symm_apply g hg.continuous)]
    exact contDiff_id.sub ((hg.comp tangentProj.contDiff).smul contDiff_const)
  have hf : (e : Point (q + 1) → Point (q + 1)) =
      (fun _ => b) + (fun x => a • (R ∘ s) x) := rfl
  have hi : (e.symm : Point (q + 1) → Point (q + 1)) =
      (fun t => s.symm (a⁻¹ • t)) ∘ R.symm ∘ (fun y => y - b) := by
    funext y
    rw [shearChart_symm_apply]
    exact (euclideanShear_symm_apply g hg.continuous _).symm
  constructor
  · rw [hf, iteratedFDeriv_add contDiff_const ((R.contDiff.comp hs).const_smul a |>.of_le (by simp)),
      iteratedFDeriv_const_of_ne hj.ne']
    simp only [zero_add]
    rw [iteratedFDeriv_const_smul_apply' ((R.contDiff.comp hs).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      R.norm_iteratedFDeriv_comp_left _ x j]
    exact (mul_le_mul_of_nonneg_left (shear_chart_core_bound hg hJ j hj x).1 ha.le).trans_eq (mul_comm _ _)
  · rw [hi, show ((fun t => s.symm (a⁻¹ • t)) ∘ R.symm ∘ (fun y => y - b)) =
        (fun y => (((fun t => s.symm (a⁻¹ • t)) ∘ R.symm) (y - b))) from rfl,
      iteratedFDeriv_comp_sub, R.symm.norm_iteratedFDeriv_comp_right _ (x - b) j,
      iteratedFDeriv_comp_const_smul a⁻¹ (hS.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr ha) _),
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_mul]
    exact (shear_chart_core_bound hg hJ j hj _).2

private def chartBump : ContDiffBump (0 : Point q) where
  rIn := 3
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem scaledHeight_deriv {ρ a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 5 * a < ρ)
    {h : Point q → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0) {M : ℕ → ℝ}
    (hM : ∀ j z, z ∈ Metric.ball 0 ρ → ‖iteratedFDeriv ℝ j h z‖ ≤ M j)
    (j : ℕ) (x : Point q) (hx : x ∈ Metric.ball 0 5) :
    ‖iteratedFDeriv ℝ j (fun z : Point q => a⁻¹ * h (a • z)) x‖ ≤ 5 * max (M 1) (M j) := by
  have hax : a • x ∈ Metric.ball (0 : Point q) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) ha).trans (by linarith)
  have hM' : ∀ j, 0 ≤ M j := fun j => (norm_nonneg _).trans (hM j _ hax)
  cases j with
  | zero =>
    have hρ0 : 0 < ρ := (by positivity : 0 < 5 * a).trans hρ
    have hh' := (convex_ball (0 : Point q) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hh.differentiable (by simp) z)
      (fun z hz => by simpa using hM 1 z hz)
      (Metric.mem_ball_self hρ0) hax
    rw [h0, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs a, abs_of_pos ha] at hh'
    rw [norm_iteratedFDeriv_zero, norm_mul, Real.norm_eq_abs a⁻¹, abs_of_pos (inv_pos.mpr ha)]
    have hs : a⁻¹ * ‖h (a • x)‖ ≤ M 1 * ‖x‖ := by
      have hi := mul_le_mul_of_nonneg_left hh' (inv_nonneg.mpr ha.le)
      rwa [mul_left_comm, ← mul_assoc a⁻¹ a, inv_mul_cancel₀ ha.ne', one_mul] at hi
    exact hs.trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (hM' 1)).trans
      (by rw [mul_comm (M 1)]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  | succ j =>
    change ‖iteratedFDeriv ℝ (j + 1) (fun z : Point q => a⁻¹ • h (a • z)) x‖ ≤ _
    have hscaled : ContDiff ℝ ∞ (fun z : Point q => h (a • z)) :=
      hh.comp (contDiff_id.const_smul a)
    rw [iteratedFDeriv_const_smul_apply' (hscaled.contDiffAt.of_le (by simp)),
      iteratedFDeriv_comp_const_smul a (hh.of_le (by simp)), norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), Real.norm_eq_abs, abs_of_pos (pow_pos ha _),
      pow_succ, ← mul_assoc, mul_left_comm a⁻¹ (a ^ j),
      inv_mul_cancel₀ ha.ne', mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le ha1)).trans
      ((hM _ _ hax).trans (le_trans (le_max_right _ _) (le_mul_of_one_le_left
        (le_trans (hM' 1) (le_max_left _ _)) (by norm_num))))

private theorem cutoffHeights_uniform (M : ℕ → ℝ) :
    ∃ J : ℕ → ℝ, (∀ j, 0 ≤ J j) ∧ ∀ {ρ a : ℝ}, 0 < a → a ≤ 1 → 5 * a < ρ →
      ∀ {h : Point q → ℝ}, ContDiff ℝ ∞ h → h 0 = 0 →
      (∀ j z, z ∈ Metric.ball 0 ρ → ‖iteratedFDeriv ℝ j h z‖ ≤ M j) →
      ∃ g : Point q → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
        (∀ x ∈ Metric.ball 0 3, g x = a⁻¹ * h (a • x)) ∧
        ∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ J j := by
  let η : ContDiffBump (0 : Point q) := chartBump
  obtain hη := fun j => η.hasCompactSupport.exists_bound_iteratedFDeriv η.contDiff j
  choose C hC hηC using hη
  let J := fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C j * (5 * max 0 (max (M 1) (M (j - i))))
  have hJ (j : ℕ) : 0 ≤ J j := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC j))
      (mul_nonneg (by norm_num) (le_max_left _ _))
  refine ⟨J, hJ, ?_⟩
  intro ρ a ha ha1 hρ h hh h0 hM
  let u := fun z : Point q => a⁻¹ * h (a • z)
  let g := fun z : Point q => η z * u z
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul (hh.comp (contDiff_id.const_smul a))
  have hg : ContDiff ℝ ∞ g := η.contDiff.mul hu
  refine ⟨g, hg, by simp [g, u, h0], fun z hz => ?_, fun j z => ?_⟩
  · have hη1 : η z = 1 := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [g, hη1, u]
  · by_cases hz : z ∈ Metric.ball (0 : Point q) 5
    · refine (norm_iteratedFDeriv_mul_le η.contDiff hu z (by simp)).trans ?_
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hηC j i hij z) (by positivity))
        ((scaledHeight_deriv ha ha1 hρ hh h0 hM (j - i) z hz).trans ?_)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC j))
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    · have he : g =ᶠ[𝓝 z] (fun _ => 0) := by
        have hz' : z ∈ (Metric.closedBall (0 : Point q) 4)ᶜ := fun hz' =>
          hz (Metric.closedBall_subset_ball (by norm_num) hz')
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz'] with y hy
        have hy' : η.rOut ≤ dist y 0 := le_of_lt (lt_of_not_ge (fun hh => (show y ∉ Metric.closedBall (0 : Point q) 4 from hy) hh))
        simp [g, η.zero_of_le_dist hy']
      rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      simpa using hJ j

private def inwardRotation {ν : Point (q + 1)} {E : Point q →ₗᵢ[ℝ] Point (q + 1)}
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0}) :
    Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1) := by
  let e := splitHomeo.trans (inwardChart 0 ν E hν hE)
  have he (x : Point (q + 1)) : e x = E (tangentProj x) - x (Fin.last q) • ν := by
    change inwardChart 0 ν E hν hE (tangentProj x, x (Fin.last q)) = _
    rw [inwardChart_apply, zero_add]
  refine { toEquiv := e.toEquiv
           map_add' := ?_
           map_smul' := ?_
           norm_map' := ?_ }
  · intro x y
    change e (x + y) = e x + e y
    simp only [he, map_add, PiLp.add_apply, add_smul]
    abel
  · intro a x
    change e (a • x) = a • e x
    simp [he, smul_sub, map_smul, smul_smul, PiLp.smul_apply]
  · intro x
    change ‖e x‖ = ‖x‖
    have horth : inner ℝ (E (tangentProj x)) ν = 0 := by
      have hx : E (tangentProj x) ∈ LinearMap.range E.toLinearMap := ⟨_, rfl⟩
      change E (tangentProj x) ∈ (LinearMap.range E.toLinearMap : Set _) at hx
      rwa [hE] at hx
    apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [he, norm_sub_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, sub_zero,
      E.norm_map, norm_smul, hν, mul_one, ← splitLast.norm_map x, WithLp.prod_norm_sq_eq_of_L2]
    rfl

private theorem inwardRotation_apply {ν : Point (q + 1)} {E : Point q →ₗᵢ[ℝ] Point (q + 1)}
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0})
    (x : Point (q + 1)) :
    inwardRotation hν hE x = E (tangentProj x) - x (Fin.last q) • ν := by
  change inwardChart 0 ν E hν hE (tangentProj x, x (Fin.last q)) = _
  rw [inwardChart_apply, zero_add]

private theorem shear_size {g : Point q → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0)
    {J : ℕ → ℝ} (hJ : ∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ J j)
    (x : Point (q + 1)) :
    ‖x + g (tangentProj x) • lastVector‖ ≤ (1 + J 1) * ‖x‖ ∧
    ‖x - g (tangentProj x) • lastVector‖ ≤ (1 + J 1) * ‖x‖ := by
  have hJ1 : 0 ≤ J 1 := (norm_nonneg _).trans (hJ 1 0)
  have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.differentiable (by simp) z)
    (fun z _ => by simpa using hJ 1 z) (mem_univ (0 : Point q)) (mem_univ (tangentProj x))
  rw [h0, sub_zero, sub_zero] at hh
  have hx := (tangentProj.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) tangentProj_norm)
  have hgv : ‖g (tangentProj x) • lastVector (q := q)‖ ≤ J 1 * ‖x‖ := by
    rw [norm_smul, lastVector_norm, mul_one]
    exact hh.trans (mul_le_mul_of_nonneg_left hx hJ1)
  rw [add_mul, one_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add_right hgv _),
    (norm_sub_le _ _).trans (add_le_add_right hgv _)⟩

private theorem shearChart_balls {a c r : ℝ} (ha : 0 < a) (hr : 0 < r) (hac : a = c * r)
    (b : Point (q + 1)) (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1))
    {g : Point q → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0)
    {J : ℕ → ℝ} (hJ : ∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ J j)
    (hc : c * (1 + J 1) ≤ 1 / 8) :
    let e := shearChart a ha.ne' b R g hg.continuous
    e 0 = b ∧ e '' Metric.ball 0 2 ⊆ Metric.ball b r ∧
      Metric.ball b (c * a) ⊆ e '' Metric.ball 0 (1 / 4) := by
  let e := shearChart a ha.ne' b R g hg.continuous
  change e 0 = b ∧ e '' Metric.ball 0 2 ⊆ Metric.ball b r ∧
    Metric.ball b (c * a) ⊆ e '' Metric.ball 0 (1 / 4)
  have hP : 0 < 1 + J 1 := by linarith [(norm_nonneg _).trans (hJ 1 0)]
  refine ⟨by simp [e, shearChart_apply, h0], ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, shearChart_apply, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha, R.norm_map]
    have hz' := mem_ball_zero_iff.mp hz
    have hsize := (shear_size hg h0 hJ z).1
    nlinarith [mul_le_mul_of_nonneg_left hsize ha.le,
      mul_le_mul_of_nonneg_right hc hr.le,
      mul_lt_mul_of_pos_left hz' (mul_pos ha hP), show a * (1 + J 1) = c * (1 + J 1) * r by rw [hac]; ring]
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_ball_zero_iff, shearChart_symm_apply]
    have hsize := (shear_size hg h0 hJ (a⁻¹ • R.symm (y - b))).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), R.symm.norm_map] at hsize
    have hy' : ‖y - b‖ < c * a := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    refine hsize.trans_lt ?_
    calc
      _ < (1 + J 1) * (a⁻¹ * (c * a)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy' (inv_pos.mpr ha)) hP
      _ ≤ 1 / 8 := by
        rw [show (1 + J 1) * (a⁻¹ * (c * a)) = c * (1 + J 1) by
          field_simp
          ]
        exact hc
      _ < 1 / 4 := by norm_num

private theorem closure_side_chart {D H B : Set (Point (q + 1))}
    {e : Point (q + 1) ≃ₜ Point (q + 1)} (hB : IsOpen B)
    (h : ∀ z ∈ B, e z ∈ D ↔ z ∈ H) {z : Point (q + 1)} (hz : z ∈ B) :
    e z ∈ closure D ↔ z ∈ closure H := by
  have he : (e ⁻¹' D) ∩ B = H ∩ B := by
    ext x
    exact ⟨fun hx => ⟨(h x hx.2).1 hx.1, hx.2⟩, fun hx => ⟨(h x hx.2).2 hx.1, hx.2⟩⟩
  change z ∈ e ⁻¹' closure D ↔ _
  rw [e.preimage_closure]
  exact ⟨fun hx => closure_mono inter_subset_left (he ▸ hB.closure_inter ⟨hx, hz⟩),
    fun hx => closure_mono inter_subset_left (he.symm ▸ hB.closure_inter ⟨hx, hz⟩)⟩

private theorem shearChart_inward_formula {a : ℝ} (ha : 0 < a) {b ν : Point (q + 1)}
    {E : Point q →ₗᵢ[ℝ] Point (q + 1)}
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0})
    {g : Point q → ℝ} (hg : Continuous g) (x : Point (q + 1)) :
    shearChart a ha.ne' b (inwardRotation hν hE) g hg x =
      b + E (a • tangentProj x) - (a * (x (Fin.last q) + g (tangentProj x))) • ν := by
  rw [shearChart_apply, inwardRotation_apply]
  rw [map_add, map_smul, tangentProj_lastVector, smul_zero, add_zero]
  simp [map_smul, lastVector, basis, smul_sub, smul_smul, add_sub_assoc]

/-- Chart facts with global bounds for the derivatives of the cutoff shear. -/
public structure GraphPatchChart (D : Set (Point (q + 1))) (flat : Bool)
    (b : Point (q + 1)) (r a c : ℝ) (L : ℕ → ℝ) where
  e : Point (q + 1) ≃ₜ Point (q + 1)
  smooth : ContDiff ℝ ∞ (e : Point (q + 1) → Point (q + 1))
  smooth_inv : ContDiff ℝ ∞ (e.symm : Point (q + 1) → Point (q + 1))
  center : e 0 = b
  image_ball : e '' Metric.ball 0 2 ⊆ Metric.ball b r
  covers_ball : Metric.ball b (c * a) ⊆ e '' Metric.ball 0 (1 / 4)
  side : ∀ z ∈ Metric.ball 0 2, e z ∈ D ↔ z ∈ flatRegion q flat
  map_volume : ∀ S : Set (Point (q + 1)), MeasurableSet S →
    Measure.map e (volume.restrict S) =
      ENNReal.ofReal (a⁻¹ ^ (q + 1)) • volume.restrict (e '' S)
  bounds : ∀ j : ℕ, 0 < j → ∀ x,
    ‖iteratedFDeriv ℝ j e x‖ ≤ L j * a ∧ a ^ j * ‖iteratedFDeriv ℝ j e.symm x‖ ≤ L j
  div_column : ∀ i x, ∑ j, derivCoord j (fun y => derivCoord i e (e.symm y) j) x = 0

private theorem shearChart_package {a c r : ℝ} (ha : 0 < a) (hr : 0 < r) (hac : a = c * r)
    {D : Set (Point (q + 1))} {flat : Bool} {b : Point (q + 1)}
    (R : Point (q + 1) ≃ₗᵢ[ℝ] Point (q + 1)) {g : Point q → ℝ}
    (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0)
    {J : ℕ → ℝ} (hJ : ∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ J j)
    (hc : c * (1 + J 1) ≤ 1 / 8)
    (hside : ∀ z ∈ Metric.ball 0 2, shearChart a ha.ne' b R g hg.continuous z ∈ D ↔
      z ∈ flatRegion q flat) :
    Nonempty (GraphPatchChart D flat b r a c (fun j => 1 + J j)) := by
  obtain ⟨hsm, hsi⟩ := shearChart_smooth a ha.ne' b R hg
  obtain ⟨hcenter, hball, hcover⟩ := shearChart_balls ha hr hac b R hg h0 hJ hc
  exact ⟨⟨_, hsm, hsi, hcenter, hball, hcover, hside, shearChart_measure a ha b R g hg.continuous,
    shearChart_bounds a ha b R hg hJ, shearChart_div a ha.ne' b R hg⟩⟩

private theorem curvedChart_side {a ρ : ℝ} (ha : 0 < a) {b ν : Point (q + 1)}
    {D : Set (Point (q + 1))} {E : Point q →ₗᵢ[ℝ] Point (q + 1)}
    {h g : Point q → ℝ} (hgraph : BoundaryGraph D b ν ρ E h)
    (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0)
    {J : ℕ → ℝ} (hJ : ∀ j x, ‖iteratedFDeriv ℝ j g x‖ ≤ J j)
    (hsmall : 2 * a * (1 + J 1) < ρ)
    (hagree : ∀ x ∈ Metric.ball 0 3, g x = a⁻¹ * h (a • x))
    (z : Point (q + 1)) (hz : z ∈ Metric.ball 0 2) :
    shearChart a ha.ne' b (inwardRotation hgraph.1 hgraph.2.1) g hg.continuous z ∈ D ↔
      z ∈ flatRegion q false := by
  have hz' := mem_ball_zero_iff.mp hz
  have htan : ‖tangentProj z‖ ≤ ‖z‖ :=
    (tangentProj.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) tangentProj_norm)
  have hJ1 := (norm_nonneg _).trans (hJ 1 (0 : Point q))
  have ht3 : tangentProj z ∈ Metric.ball 0 3 := mem_ball_zero_iff.mpr (by linarith)
  have htρ : a • tangentProj z ∈ Metric.ball 0 ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    nlinarith [mul_lt_mul_of_pos_left (htan.trans_lt hz') ha,
      mul_nonneg ha.le hJ1]
  let t := a * (z (Fin.last q) + g (tangentProj z))
  have ht : t ∈ Ioo (-ρ) ρ := by
    let y := z + g (tangentProj z) • lastVector
    have hy : |y (Fin.last q)| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (Fin.last q)
    have hty : t = a * y (Fin.last q) := by simp [t, y, lastVector, basis]
    change -ρ < t ∧ t < ρ
    rw [← abs_lt, hty, abs_mul, abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left (hy.trans (shear_size hg h0 hJ z).1) ha.le).trans_lt ?_
    calc
      _ < a * ((1 + J 1) * 2) := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left hz' (by linarith)) ha
      _ < ρ := by linarith only [hsmall, show a * ((1 + J 1) * 2) = 2 * a * (1 + J 1) by ring]
  rw [shearChart_inward_formula ha, hgraph.2.2.2.2.2.2 _ htρ _ ht]
  change h (a • tangentProj z) < a * (z (Fin.last q) + g (tangentProj z)) ↔ 0 < z (Fin.last q)
  rw [hagree _ ht3, mul_add, ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul]
  exact (lt_add_iff_pos_left _).trans (mul_pos_iff_of_pos_left ha)

private theorem halfChart_side {a off : ℝ} (ha : 0 < a) {b ν : Point (q + 1)}
    {E : Point q →ₗᵢ[ℝ] Point (q + 1)}
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0})
    (hb : b ∈ frontier (halfSpace ν off)) (z : Point (q + 1)) :
    shearChart a ha.ne' b (inwardRotation hν hE) (fun _ => 0) continuous_const z ∈ halfSpace ν off ↔
      z ∈ flatRegion q false := by
  have hlevel : inner ℝ b ν = off :=
    frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const hb
  have hEt : E (a • tangentProj z) ∈ (LinearMap.range E.toLinearMap : Set _) := ⟨_, rfl⟩
  rw [hE] at hEt
  have hnormal : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [shearChart_inward_formula ha]
  change inner ℝ (b + E (a • tangentProj z) - (a * (z (Fin.last q) + 0)) • ν) ν < off ↔
    0 < z (Fin.last q)
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, hlevel, hEt, hnormal, add_zero,
    mul_one, add_zero, sub_lt_self_iff]
  exact mul_pos_iff_of_pos_left ha

/-- Choose chart constants before the domain, patch and data. -/
public theorem graphPatchChart_exists (charts : DomainClassCharts.Stmt)
    (Ω : Domain (q + 1)) (hd : 2 ≤ q + 1) :
    ∃ (c : ℝ) (L : ℕ → ℝ), 0 < c ∧ c ≤ 1 ∧ (∀ j, 1 ≤ L j) ∧
      ∀ (D : Set (Point (q + 1))) (n : Point (q + 1) → Point (q + 1)),
      InDomainClass Ω D n → ∀ (flat : Bool) (b : Point (q + 1)) (r : ℝ),
      0 < r → (r ≤ 2 ∨ D = univ ∨ ∃ ν t, ‖ν‖ = 1 ∧ D = halfSpace ν t) →
      (if flat then Metric.ball b r ⊆ D else b ∈ frontier D) →
      Nonempty (GraphPatchChart D flat b r (c * r) c L) := by
  obtain ⟨ρ, M, hρ, hρ1, _, hcharts⟩ := charts Ω hd
  obtain ⟨J, hJ, hcutoff⟩ := cutoffHeights_uniform (q := q) M
  let c := ρ / (32 * (1 + J 1))
  have hden : 0 < 1 + J 1 := by linarith [hJ 1]
  have hc : 0 < c := div_pos hρ (by positivity)
  have hce : c * (1 + J 1) = ρ / 32 := by dsimp [c]; field_simp
  have hcρ : c ≤ ρ / 32 := by
    rw [← hce]
    exact le_mul_of_one_le_right hc.le (by linarith [hJ 1])
  have hcone : c ≤ 1 := by linarith
  have hc8 : c * (1 + J 1) ≤ 1 / 8 := by rw [hce]; linarith
  refine ⟨c, fun j => 1 + J j, hc, hcone, fun j => by linarith [hJ j],
    fun D n hD flat b r hr hsize hb => ?_⟩
  let a := c * r
  have ha : 0 < a := mul_pos hc hr
  have hzJ (j : ℕ) (z : Point q) : ‖iteratedFDeriv ℝ j (fun _ : Point q => (0 : ℝ)) z‖ ≤ J j := by
    simpa using hJ j
  cases flat with
  | true =>
    let R := LinearIsometryEquiv.refl ℝ (Point (q + 1))
    refine shearChart_package ha hr rfl R contDiff_const rfl hzJ hc8 (fun z hz => ?_)
    have hB := (shearChart_balls ha hr rfl b R contDiff_const rfl hzJ hc8).2.1
    exact iff_of_true (hb (hB ⟨z, hz, rfl⟩)) (by simp [flatRegion])
  | false =>
    rcases hsize with hr2 | rfl | ⟨ν, off, hν, rfl⟩
    · obtain ⟨E, h, hgraph, hM⟩ := hcharts D n hD b hb
      have ha1 : a ≤ 1 := by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left hr2 hc.le]
      have haρ : 5 * a < ρ := by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left hr2 hc.le]
      obtain ⟨g, hg, h0, hagree, hgb⟩ := hcutoff ha ha1 haρ hgraph.2.2.1 hgraph.2.2.2.1 hM
      have hsmall : 2 * a * (1 + J 1) < ρ := by
        have hh : 2 * a * (1 + J 1) = 2 * r * (ρ / 32) := by
          rw [← hce]; dsimp [a]; ring
        rw [hh]
        nlinarith [mul_le_mul_of_nonneg_right hr2 hρ.le]
      exact shearChart_package ha hr rfl (inwardRotation hgraph.1 hgraph.2.1) hg h0 hgb hc8
        (curvedChart_side ha hgraph hg h0 hgb hsmall hagree)
    · simp at hb
    · have hclass : InDomainClass Ω (halfSpace ν off) (fun _ => ν) := Or.inr (Or.inl
        ⟨ν, hν, off, rfl, fun _ _ => rfl⟩)
      obtain ⟨E, _, hgraph, _⟩ := hcharts (halfSpace ν off) (fun _ => ν) hclass b hb
      exact shearChart_package ha hr rfl (inwardRotation hgraph.1 hgraph.2.1)
        contDiff_const rfl hzJ hc8 fun z _ => halfChart_side ha hgraph.1 hgraph.2.1 hb z

/-- Side agreement extends to the closures on the open normalized ball. -/
public theorem GraphPatchChart.closure_side {D : Set (Point (q + 1))} {flat : Bool}
    {b : Point (q + 1)} {r a c : ℝ} {L : ℕ → ℝ} (chart : GraphPatchChart D flat b r a c L)
    {z : Point (q + 1)} (hz : z ∈ Metric.ball 0 2) :
    chart.e z ∈ closure D ↔ z ∈ closure (flatRegion q flat) :=
  closure_side_chart Metric.isOpen_ball chart.side hz

end BoundaryLayers
