/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! Joint smoothness of families of solutions, and Taylor bounds for the data.
Expansion paper, the rule for parameters in Section 4.3. -/

open Set Filter Asymptotics
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Parameters

variable {d : ℕ}

/-! ## The abstract lemma -/

/-- A family of functions of `(p,z)`, smooth in `z`, whose `z` derivatives are Lipschitz in `p` and have, up to a
quadratic error in `p`, the derivatives given by other members of the family, is jointly smooth. -/
public theorem contDiffOn_of_estimates {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (Point d)} (hU : IsOpen U) {S : Set E}
    (hS : UniqueDiffOn ℝ S) {ι : Type*} (W : ι → Point d × E → G) (next : ι → Fin d → ι)
    (smooth : ∀ i, ∀ p ∈ U, ContDiffOn ℝ ∞ (fun z => W i (p, z)) S)
    (est : ∀ i (n : ℕ), ∀ p ∈ U, ∀ z₀ ∈ S, ∃ C : ℝ, ∀ᶠ x in (𝓝 (0 : Point d)) ×ˢ (𝓝[S] z₀),
      ‖iteratedFDerivWithin ℝ n (fun y => W i (p + x.1, y)) S x.2 -
          iteratedFDerivWithin ℝ n (fun y => W i (p, y)) S x.2‖ ≤ C * ‖x.1‖ ∧
      ‖iteratedFDerivWithin ℝ n (fun y => W i (p + x.1, y)) S x.2 -
          iteratedFDerivWithin ℝ n (fun y => W i (p, y)) S x.2 -
          ∑ b, x.1 b • iteratedFDerivWithin ℝ n (fun y => W (next i b) (p, y)) S x.2‖ ≤ C * ‖x.1‖ ^ 2)
    (i : ι) : ContDiffOn ℝ ∞ (W i) (U ×ˢ S) := by
  let D := fun (n : ℕ) (i : ι) (x : Point d × E) =>
    iteratedFDerivWithin ℝ n (fun y => W i (x.1, y)) S x.2
  have hz : ∀ (n : ℕ) (i : ι), ∀ p ∈ U, ContinuousOn (fun z => D n i (p, z)) S := fun n i p hp =>
    (smooth i p hp).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hS
  have hdp : ∀ (n : ℕ) (i : ι), ∀ p ∈ U, ∀ z ∈ S, HasFDerivAt (fun q => D n i (q, z))
      (∑ b, (EuclideanSpace.proj b : Point d →L[ℝ] ℝ).smulRight (D n (next i b) (p, z))) p := by
    intro n i p hp z hzS
    obtain ⟨C, hC⟩ := est i n p hp z hzS
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hO : (fun h => D n i (p + h, z) - D n i (p, z) -
        (∑ b, (EuclideanSpace.proj b : Point d →L[ℝ] ℝ).smulRight (D n (next i b) (p, z))) h)
        =O[𝓝 0] fun h : Point d => ‖h‖ ^ 2 := by
      refine IsBigO.of_bound C (hC.curry.mono fun h hh => ?_)
      have := (hh.self_of_nhdsWithin hzS).2
      simpa [D, _root_.sum_apply] using this
    exact hO.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)
  have hc : ∀ (n : ℕ) (i : ι), ContinuousOn (D n i) (U ×ˢ S) := by
    rintro n i ⟨p, z₀⟩ ⟨hp, hz₀⟩
    obtain ⟨C, hC⟩ := est i n p hp z₀ hz₀
    have h1 : Tendsto (fun x : Point d × E => x.1 - p) (𝓝[U ×ˢ S] (p, z₀)) (𝓝 0) := by
      have : Tendsto (fun x : Point d × E => x.1 - p) (𝓝 (p, z₀)) (𝓝 (p - p)) :=
        (continuous_fst.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto Prod.snd (𝓝[U ×ˢ S] (p, z₀)) (𝓝[S] z₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_mem_nhdsWithin.mono fun x hx => hx.2
    have hb : ∀ᶠ x in 𝓝[U ×ˢ S] (p, z₀), ‖D n i x - D n i (p, x.2)‖ ≤ C * ‖x.1 - p‖ := by
      filter_upwards [(h1.prodMk h2).eventually hC] with x hx
      simpa [D] using hx.1
    have h3 : Tendsto (fun x => D n i x - D n i (p, x.2)) (𝓝[U ×ˢ S] (p, z₀)) (𝓝 0) := by
      refine squeeze_zero_norm' hb ?_
      simpa using h1.norm.const_mul C
    have h4 : Tendsto (fun x : Point d × E => D n i (p, x.2)) (𝓝[U ×ˢ S] (p, z₀)) (𝓝 (D n i (p, z₀))) :=
      (hz n i p hp z₀ hz₀).tendsto.comp h2
    have := h3.add h4
    simp only [sub_add_cancel, zero_add] at this
    exact this
  have main : ∀ (k : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) (i : ι)
      (T : (E [×n]→L[ℝ] G) →L[ℝ] X), ContDiffOn ℝ k (fun x => T (D n i x)) (U ×ˢ S) := by
    intro k
    induction k with
    | zero =>
        intro X _ _ n i T
        exact contDiffOn_zero.mpr (T.continuous.comp_continuousOn (hc n i))
    | succ k ih =>
        intro X _ _ n i T
        let A : Point d × E → (Point d →L[ℝ] X) := fun x =>
          ∑ b, ((ContinuousLinearMap.smulRightL ℝ (Point d) X (EuclideanSpace.proj b)).comp T)
            (D n (next i b) x)
        let B : Point d × E → (E →L[ℝ] X) := fun x =>
          ((ContinuousLinearMap.compL ℝ E (E [×n]→L[ℝ] G) X T).comp
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) G
              ).toContinuousLinearEquiv.toContinuousLinearMap) (D (n + 1) i x)
        let L : Point d × E → (Point d × E →L[ℝ] X) := fun x => (A x).coprod (B x)
        have hA : ContDiffOn ℝ k A (U ×ˢ S) :=
          ContDiffOn.sum fun b _ => ih (Point d →L[ℝ] X) n (next i b) _
        have hB : ContDiffOn ℝ k B (U ×ˢ S) := ih (E →L[ℝ] X) (n + 1) i _
        have hL : ContDiffOn ℝ k L (U ×ˢ S) := by
          have : L = fun x => (A x).comp (ContinuousLinearMap.fst ℝ (Point d) E) +
              (B x).comp (ContinuousLinearMap.snd ℝ (Point d) E) := rfl
          rw [this]
          exact (hA.clm_comp contDiffOn_const).add (hB.clm_comp contDiffOn_const)
        have hder : ∀ x ∈ U ×ˢ S, HasFDerivWithinAt (fun x => T (D n i x)) (L x) (U ×ˢ S) x := by
          rintro ⟨p, z⟩ ⟨hp, hzS⟩
          have hwz : HasFDerivWithinAt (fun y => T (D n i (p, y))) (B (p, z)) S z := by
            have hd := ((smooth i p hp).differentiableOn_iteratedFDerivWithin (m := n)
              (by exact_mod_cast ENat.natCast_lt_top n) hS) z hzS
            have h := hd.hasFDerivWithinAt
            rw [fderivWithin_iteratedFDerivWithin] at h
            exact T.hasFDerivAt.comp_hasFDerivWithinAt z h
          have hwp : ∀ q ∈ U, ∀ y ∈ S, HasFDerivAt (fun q => T (D n i (q, y))) (A (q, y)) q := by
            intro q hq y hy
            have h := T.hasFDerivAt.comp q (hdp n i q hq y hy)
            refine h.congr_fderiv ?_
            ext v
            simp [A]
          have hAc : ContinuousWithinAt A (U ×ˢ S) (p, z) := hA.continuousOn (p, z) ⟨hp, hzS⟩
          rw [hasFDerivWithinAt_iff_isLittleO]
          have h1 : (fun x : Point d × E => T (D n i (p, x.2)) - T (D n i (p, z)) -
              B (p, z) (x.2 - z)) =o[𝓝[U ×ˢ S] (p, z)] fun x => x - (p, z) := by
            have h2 : Tendsto Prod.snd (𝓝[U ×ˢ S] (p, z)) (𝓝[S] z) := by
              refine tendsto_nhdsWithin_iff.mpr
                ⟨continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
              exact eventually_mem_nhdsWithin.mono fun x hx => hx.2
            refine (hwz.isLittleO.comp_tendsto h2).trans_isBigO ?_
            exact IsBigO.of_bound 1 (Eventually.of_forall fun x => by
              simpa using norm_snd_le (x - (p, z)))
          have h3 : (fun x : Point d × E => T (D n i x) - T (D n i (p, x.2)) -
              A (p, z) (x.1 - p)) =o[𝓝[U ×ˢ S] (p, z)] fun x => x - (p, z) := by
            rw [isLittleO_iff]
            intro ε hε
            have h4 := Metric.continuousWithinAt_iff.mp hAc ε hε
            obtain ⟨δ, hδ, h5⟩ := h4
            obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU p hp
            filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
              (Metric.ball_mem_nhds (p, z) (lt_min hδ hr))] with x hx hxb
            rw [← ball_prod_same] at hxb
            have hx1 : x.1 ∈ Metric.ball p (min δ r) := hxb.1
            have hx2 : dist x.2 z < min δ r := hxb.2
            have hsub : Metric.ball p (min δ r) ⊆ U :=
              (Metric.ball_subset_ball (min_le_right _ _)).trans hrU
            have hm := (convex_ball p (min δ r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
              (f := fun q => T (D n i (q, x.2))) (f' := fun q => A (q, x.2)) (φ := A (p, z)) (C := ε)
              (fun q hq => (hwp q (hsub hq) x.2 hx.2).hasFDerivWithinAt)
              (fun q hq => by
                rw [← dist_eq_norm]
                refine (h5 (x := (q, x.2)) ⟨hsub hq, hx.2⟩ ?_).le
                rw [Prod.dist_eq]
                exact max_lt (lt_of_lt_of_le hq (min_le_left _ _)) (lt_of_lt_of_le hx2 (min_le_left _ _)))
              (Metric.mem_ball_self (lt_min hδ hr)) hx1
            exact hm.trans (mul_le_mul_of_nonneg_left (by simpa using norm_fst_le (x - (p, z))) hε.le)
          refine (h3.add h1).congr_left fun x => ?_
          simp only [L, ContinuousLinearMap.coprod_apply, Prod.fst_sub, Prod.snd_sub]
          abel
        have hSU : UniqueDiffOn ℝ (U ×ˢ S) := hU.uniqueDiffOn.prod hS
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hSU]
        refine ⟨fun x hx => (hder x hx).differentiableWithinAt, by simp, ?_⟩
        exact hL.congr fun x hx => (hder x hx).fderivWithin (hSU x hx)
  refine contDiffOn_infty.mpr fun k => ?_
  have h := main k G 0 i
    (continuousMultilinearCurryFin0 ℝ E G).toContinuousLinearEquiv.toContinuousLinearMap
  refine h.congr fun x hx => ?_
  simp [D]

/-! ## Derivatives of the data with respect to the parameter -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `f` with respect to the parameter in the direction `v`. -/
@[expose] public def paramD (v : Point d) (f : Point d × E → F) (x : Point d × E) : F := fderiv ℝ f x (v, 0)

public theorem contDiffOn_paramD {f : Point d × E → F} {V : Set (Point d × E)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (v : Point d) : ContDiffOn ℝ ∞ (paramD v f) V :=
  (hf.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const

private theorem slice_contDiffAt {f : Point d × E → F} {p : Point d} {z : E}
    (hf : ContDiffAt ℝ ∞ f (p, z)) : ContDiffAt ℝ ∞ (fun y => f (p, y)) z :=
  hf.comp z (contDiffAt_const.prodMk contDiffAt_id)

private theorem fderiv_slice {f : Point d × E → F} {p : Point d} {z : E} (hf : DifferentiableAt ℝ f (p, z)) :
    fderiv ℝ (fun y => f (p, y)) z = (fderiv ℝ f (p, z)).comp (ContinuousLinearMap.inr ℝ (Point d) E) :=
  (hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)).fderiv

/-- The derivatives in `z` of the slice are restrictions of the full derivatives. -/
public theorem norm_iteratedFDeriv_slice_le {f : Point d × E → F} {V : Set (Point d × E)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) {p : Point d} {z : E} (hz : (p, z) ∈ V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (p, y)) z‖ ≤ ‖iteratedFDeriv ℝ n f (p, z)‖ := by
  let W : Set (Point d × E) := (fun x => (p, (0 : E)) + x) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ ∞ (fun x => f ((p, 0) + x)) W :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hx => hx
  have hz' : (ContinuousLinearMap.inr ℝ (Point d) E) z ∈ W := by
    change (p, (0 : E)) + (0, z) ∈ V
    simpa using hz
  have h := (ContinuousLinearMap.inr ℝ (Point d) E).iteratedFDerivWithin_comp_right hg hW.uniqueDiffOn
    (hW.preimage (ContinuousLinearMap.inr ℝ (Point d) E).continuous).uniqueDiffOn hz' (i := n)
    (by exact_mod_cast le_top)
  have he : (fun x => f ((p, 0) + x)) ∘ (ContinuousLinearMap.inr ℝ (Point d) E) = fun y => f (p, y) := by
    funext y
    simp
  rw [he, iteratedFDerivWithin_of_isOpen n (hW.preimage (ContinuousLinearMap.inr ℝ (Point d) E).continuous)
    hz', iteratedFDerivWithin_of_isOpen n hW hz', iteratedFDeriv_comp_add_left] at h
  have h0 : (p, (0 : E)) + (ContinuousLinearMap.inr ℝ (Point d) E) z = (p, z) := by simp
  rw [h, h0]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  simp

/-- A derivative in a parameter direction commutes with the derivatives in `z`. -/
public theorem hasDerivAt_iteratedFDeriv_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point d × E → F} {V : Set (Point d × E)} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (v : Point d)
    (n : ℕ) {p : Point d} {z : E} (hz : (p, z) ∈ V) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n (fun y => f (p + s • v, y)) z)
      (iteratedFDeriv ℝ n (fun y => paramD v f (p, y)) z) 0 := by
  induction n generalizing F p z with
  | zero =>
      have hd : DifferentiableAt ℝ f (p, z) :=
        (hf.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
      have hl : HasDerivAt (fun s : ℝ => (p + s • v, z)) (v, 0) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
        exact h1.prodMk (hasDerivAt_const _ _)
      have h : HasDerivAt (fun s : ℝ => f (p + s • v, z)) (paramD v f (p, z)) 0 := by
        have hd' : HasFDerivAt f (fderiv ℝ f (p, z)) (p + (0 : ℝ) • v, z) := by
          simpa using hd.hasFDerivAt
        exact hd'.comp_hasDerivAt (0 : ℝ) hl
      have := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using! this
  | succ n ih =>
      let g : Point d × E → (E →L[ℝ] F) := fun x => (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ (Point d) E)
      have hg : ContDiffOn ℝ ∞ g V := (hf.fderiv_of_isOpen hV (by simp)).clm_comp contDiffOn_const
      let e := (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hsl : ∀ q : Point d, (q, z) ∈ V →
          iteratedFDeriv ℝ (n + 1) (fun y => f (q, y)) z = e (iteratedFDeriv ℝ n (fun y => g (q, y)) z) := by
        intro q hq
        rw [iteratedFDeriv_succ_eq_comp_right]
        have he : (fun y => fderiv ℝ (fun y => f (q, y)) y) =ᶠ[𝓝 z] fun y => g (q, y) := by
          have : ∀ᶠ y in 𝓝 z, (q, y) ∈ V :=
            (Continuous.prodMk_right q).continuousAt.preimage_mem_nhds (hV.mem_nhds hq)
          filter_upwards [this] with y hy
          exact fderiv_slice ((hf.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp))
        simp only [Function.comp_apply]
        rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
        rfl
      have hgv : (fun y => paramD v g (p, y)) =ᶠ[𝓝 z] fun y => fderiv ℝ (fun y => paramD v f (p, y)) y := by
        have : ∀ᶠ y in 𝓝 z, (p, y) ∈ V :=
          (Continuous.prodMk_right p).continuousAt.preimage_mem_nhds (hV.mem_nhds hz)
        filter_upwards [this] with y hy
        have hc : ContDiffAt ℝ ∞ f (p, y) := hf.contDiffAt (hV.mem_nhds hy)
        have hd2 : DifferentiableAt ℝ (fderiv ℝ f) (p, y) :=
          (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        have hpv : DifferentiableAt ℝ (paramD v f) (p, y) :=
          ((contDiffOn_paramD hV hf v).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
        have hsym : IsSymmSndFDerivAt ℝ f (p, y) := hc.isSymmSndFDerivAt (by simp)
        rw [fderiv_slice hpv]
        ext w
        have h1 : fderiv ℝ g (p, y) (v, 0) w = fderiv ℝ (fderiv ℝ f) (p, y) (v, 0) (0, w) := by
          have h : HasFDerivAt g (((ContinuousLinearMap.compL ℝ E (Point d × E) F).flip
              (ContinuousLinearMap.inr ℝ (Point d) E)).comp (fderiv ℝ (fderiv ℝ f) (p, y))) (p, y) :=
            ((ContinuousLinearMap.compL ℝ E (Point d × E) F).flip
              (ContinuousLinearMap.inr ℝ (Point d) E)).hasFDerivAt.comp (p, y) hd2.hasFDerivAt
          rw [h.fderiv]
          rfl
        have h2 : fderiv ℝ (paramD v f) (p, y) (0, w) = fderiv ℝ (fderiv ℝ f) (p, y) (0, w) (v, 0) := by
          have h := hd2.hasFDerivAt.clm_apply (hasFDerivAt_const ((v, 0) : Point d × E) (p, y))
          rw [show paramD v f = (fun x => fderiv ℝ f x (v, 0)) from rfl, h.fderiv]
          simp
        change fderiv ℝ g (p, y) (v, 0) w = fderiv ℝ (paramD v f) (p, y) (0, w)
        rw [h1, h2]
        exact hsym _ _
      have h := e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ih hg hz)
      have he : iteratedFDeriv ℝ (n + 1) (fun y => paramD v f (p, y)) z =
          e (iteratedFDeriv ℝ n (fun y => paramD v g (p, y)) z) := by
        rw [iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply]
        rw [(hgv.iteratedFDeriv ℝ n).eq_of_nhds]
        rfl
      rw [he]
      refine h.congr_of_eventuallyEq ?_
      have : ∀ᶠ s : ℝ in 𝓝 0, (p + s • v, z) ∈ V := by
        have hc : Continuous fun s : ℝ => (p + s • v, z) := by fun_prop
        exact hc.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa using hz))
      filter_upwards [this] with s hs
      exact hsl _ hs

private theorem line_deriv {f : Point d × E → F} {V : Set (Point d × E)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (v : Point d) (n : ℕ) {p : Point d} {z : E} {s : ℝ} (hz : (p + s • v, z) ∈ V) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n (fun y => f (p + s • v, y)) z)
      (iteratedFDeriv ℝ n (fun y => paramD v f (p + s • v, y)) z) s := by
  have h := hasDerivAt_iteratedFDeriv_slice hV hf v n hz
  have h' : HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ n (fun y => f (p + s • v + r • v, y)) z)
      (iteratedFDeriv ℝ n (fun y => paramD v f (p + s • v, y)) z) (s - s) := by
    rwa [sub_self]
  have h2 := h'.comp_sub_const s s
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  have : p + s • v + (r - s) • v = p + r • v := by rw [sub_smul]; abel
  simp only [this]

public theorem norm_iteratedFDeriv_paramD_le {f : Point d × E → F} {V : Set (Point d × E)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (v : Point d) (n : ℕ) {x : Point d × E} (hx : x ∈ V) :
    ‖iteratedFDeriv ℝ n (paramD v f) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
    (hf.contDiffAt (hV.mem_nhds hx)).fderiv_right (by simp)
  have h := (ContinuousLinearMap.apply ℝ F ((v, 0) : Point d × E)).norm_iteratedFDeriv_comp_left
    (N := ∞) (n := n) hd (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => ?_
  rw [mul_comm]
  simpa [Prod.norm_def] using T.le_opNorm ((v, 0) : Point d × E)

/-- First and second order Taylor bounds in the parameter for all derivatives in `z`. -/
public theorem slice_taylor {f : Point d × E → F} {V : Set (Point d × E)} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (n : ℕ) {p h : Point d} {z : E} {M : ℝ}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (p + s • h, z) ∈ V)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (p + s • h, z)‖ ≤ M ∧
      ‖iteratedFDeriv ℝ (n + 2) f (p + s • h, z)‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => f (p + h, y)) z - iteratedFDeriv ℝ n (fun y => f (p, y)) z‖ ≤ M * ‖h‖ ∧
    ‖iteratedFDeriv ℝ n (fun y => f (p + h, y)) z - iteratedFDeriv ℝ n (fun y => f (p, y)) z -
      iteratedFDeriv ℝ n (fun y => paramD h f (p, y)) z‖ ≤ M * ‖h‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp)).1
  have h1 := contDiffOn_paramD hV hf h
  have b1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y => paramD h f (p + s • h, y)) z‖ ≤ M * ‖h‖ := by
    intro s hs
    refine (norm_iteratedFDeriv_slice_le hV h1 (hseg s hs) n).trans ?_
    refine (norm_iteratedFDeriv_paramD_le hV hf h n (hseg s hs)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s hs).1 (norm_nonneg _)
  have b2 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y => paramD h (paramD h f) (p + s • h, y)) z‖ ≤ M * ‖h‖ ^ 2 := by
    intro s hs
    refine (norm_iteratedFDeriv_slice_le hV (contDiffOn_paramD hV h1 h) (hseg s hs) n).trans ?_
    refine (norm_iteratedFDeriv_paramD_le hV h1 h n (hseg s hs)).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_paramD_le hV hf h (n + 1) (hseg s hs))
      (norm_nonneg _)).trans ?_
    calc ‖h‖ * (‖h‖ * ‖iteratedFDeriv ℝ (n + 1 + 1) f (p + s • h, z)‖)
        ≤ ‖h‖ * (‖h‖ * M) := by
          gcongr
          exact (hM s hs).2
      _ = M * ‖h‖ ^ 2 := by ring
  have mvt : ∀ (φ φ' : ℝ → (E [×n]→L[ℝ] F)) (C : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖φ' s‖ ≤ C) → ∀ s ∈ Icc (0 : ℝ) 1, ‖φ s - φ 0‖ ≤ C * s := by
    intro φ φ' C hd hb s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (f' := φ') (a := 0) (b := 1) (C := C)
      (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => hb x (Ico_subset_Icc_self hx)) s hs
    simpa using this
  have d1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n (fun y => f (p + s • h, y)) z)
      (iteratedFDeriv ℝ n (fun y => paramD h f (p + s • h, y)) z) s :=
    fun s hs => line_deriv hV hf h n (hseg s hs)
  have d2 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n (fun y => paramD h f (p + s • h, y)) z)
      (iteratedFDeriv ℝ n (fun y => paramD h (paramD h f) (p + s • h, y)) z) s :=
    fun s hs => line_deriv hV h1 h n (hseg s hs)
  constructor
  · have := mvt _ _ _ d1 b1 1 (by simp)
    simpa using this
  · have hb : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (fun y => paramD h f (p + s • h, y)) z -
          iteratedFDeriv ℝ n (fun y => paramD h f (p, y)) z‖ ≤ M * ‖h‖ ^ 2 := by
      intro s hs
      have := mvt _ _ _ d2 b2 s hs
      simp only [zero_smul, add_zero] at this
      exact this.trans (mul_le_of_le_one_right (by positivity) hs.2)
    have := mvt (fun s => iteratedFDeriv ℝ n (fun y => f (p + s • h, y)) z -
        s • iteratedFDeriv ℝ n (fun y => paramD h f (p, y)) z) _ (M * ‖h‖ ^ 2)
      (fun s hs => (d1 s hs).sub (by
        simpa using (hasDerivAt_id s).smul_const (iteratedFDeriv ℝ n (fun y => paramD h f (p, y)) z)))
      hb 1 (by simp)
    simp only [one_smul, zero_smul, add_zero, sub_zero, mul_one] at this
    rwa [sub_right_comm] at this

/-- `paramD` in a direction is the combination of the coordinate directions. -/
public theorem paramD_eq_sum (h : Point d) (f : Point d × E → F) (x : Point d × E) :
    paramD h f x = ∑ b, h b • paramD (basis b) f x := by
  have he : ((h, 0) : Point d × E) = ∑ b, h b • ((basis b, 0) : Point d × E) := by
    have hh : h = ∑ b, h b • basis b := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h]
      simp [basis]
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum] using hh
    · simp [Prod.snd_sum]
  unfold paramD
  rw [he, map_sum]
  simp only [map_smul]

end BoundaryLayers.Parameters
