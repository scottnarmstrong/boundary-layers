/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Recover
public import BoundaryLayers.Statements.Cell.Fourier
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.Main
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Projected gradients and their primitives. AKMP L807–829, SZ16 L787–813
and L1029–1036, SZ17 L560–612. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

@[expose] public def liftDirection (n v : Point d) : Point d × ℝ :=
  (project n v, -inner ℝ v n)

public theorem liftDirection_basis (n : Point d) (i : Fin d) :
    liftDirection n (basis i) = (project n (basis i), -n i) := by
  simp [liftDirection, basis, EuclideanSpace.inner_single_left]

public theorem sum_basis (v : Point d) : (∑ i, v i • basis i) = v := by
  simpa [basis] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

public theorem sum_liftDirection (n v : Point d) :
    (∑ i, v i • liftDirection n (basis i)) = liftDirection n v := by
  let L : Point d →L[ℝ] ℝ := (innerSL ℝ n)
  let A : Point d →L[ℝ] Point d := ContinuousLinearMap.id ℝ _ - L.smulRight n
  let D : Point d →L[ℝ] Point d × ℝ := A.prod (-L)
  have hD (x : Point d) : D x = liftDirection n x := by
    simp [D, A, L, liftDirection, project, real_inner_comm x n]
  simp_rw [← hD, ← map_smul, ← map_sum, sum_basis]

public theorem smoothNear_at {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E} {f : E → G}
    (h : SmoothNear s f) {x : E} (hx : x ∈ s) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hs, hf⟩ := h
  exact hf.contDiffAt (hU.mem_nhds (hs hx))

private theorem fderiv_direction {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {x v : E}
    (h : ContDiffAt ℝ ∞ f x) :
    HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ G v).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have h' : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x
    (h'.differentiableAt (by simp)).hasFDerivAt

private theorem lift_curl_gradient (n : Point d) {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) (i j : Fin d) {z : Point d × ℝ}
    (hz : z ∈ cylinder d) :
    liftDeriv n i (liftDeriv n j v) z = liftDeriv n j (liftDeriv n i v) z := by
  change fderiv ℝ (fun y => fderiv ℝ v y (project n (basis j), -n j)) z
      (project n (basis i), -n i) =
    fderiv ℝ (fun y => fderiv ℝ v y (project n (basis i), -n i)) z
      (project n (basis j), -n j)
  rw [(fderiv_direction (smoothNear_at hv hz)).fderiv,
      (fderiv_direction (smoothNear_at hv hz)).fderiv]
  exact (smoothNear_at hv hz).isSymmSndFDerivAt (by simp) _ _

section ParameterIntegral

variable {E G A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsLocallyFiniteMeasure μ]

@[expose] public def partialFirst (f : E × A → G) (z : E × A) : E →L[ℝ] G :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E A)

public theorem hasFDerivAt_compactIntegral
    {K T : Set A} (hK : IsCompact K) (hT : MeasurableSet T) (hTK : T ⊆ K)
    {U : Set E} (hU : IsOpen U) {f : E × A → G}
    (hf : SmoothNear (U ×ˢ K) f) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in T, f (y, t) ∂μ)
      (∫ t in T, partialFirst f (x, t) ∂μ) x := by
  obtain ⟨V, hV, hUV, hVf⟩ := hf
  obtain ⟨L, hL, hLx, hLU⟩ := exists_compact_subset hU hx
  have hLn := mem_of_superset (isOpen_interior.mem_nhds hLx) interior_subset
  have hpartial : ContDiffOn ℝ ∞ (partialFirst f) V :=
    (hVf.fderiv_of_isOpen hV (by simp)).clm_comp contDiffOn_const
  obtain ⟨M, hM⟩ := (hL.prod hK).bddAbove_image
    (hpartial.continuousOn.norm.mono ((prod_mono_left hLU).trans hUV))
  have hm {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      {g : E × A → H} (hg : ContinuousOn g (U ×ˢ K)) {y : E} (hy : y ∈ U) :
      IntegrableOn (fun t => g (y, t)) T μ :=
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hy, ht⟩)).integrableOn_compact hK).mono_set hTK
  have hfx := hm (hVf.continuousOn.mono hUV) hx
  have hpx := hm (hpartial.continuousOn.mono hUV) hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ.restrict T) (F' := fun y t => partialFirst f (y, t))
    (bound := fun _ => M) hLn ?_ hfx hpx.aestronglyMeasurable ?_
    (integrableOn_const (lt_of_le_of_lt (measure_mono hTK) hK.measure_lt_top).ne) ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hm (hVf.continuousOn.mono hUV) hy).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := μ) hT] with t ht y hy
    exact hM (mem_image_of_mem _ ⟨hy, hTK ht⟩)
  · filter_upwards [ae_restrict_mem (μ := μ) hT] with t ht y hy
    have hyt : (y, t) ∈ U ×ˢ K := ⟨hLU hy, hTK ht⟩
    have hd := (hVf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hUV hyt))
    have hconst : HasFDerivAt (fun x : E => (x, t)) (ContinuousLinearMap.inl ℝ E A) y := by
      have he : (fun x : E => (ContinuousLinearMap.inl ℝ E A) x + (0, t)) =
          (fun x : E => (x, t)) := by ext x <;> simp
      rw [← he]
      exact (ContinuousLinearMap.inl ℝ E A).hasFDerivAt.add_const (0, t)
    exact hd.hasFDerivAt.comp y hconst

public theorem smooth_compactIntegral
    {K T : Set A} (hK : IsCompact K) (hT : MeasurableSet T) (hTK : T ⊆ K)
    {U : Set E} (hU : IsOpen U) {f : E × A → G}
    (hf : SmoothNear (U ×ˢ K) f) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in T, f (y, t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing G with
  | zero =>
    exact contDiffOn_zero.2 fun x hx =>
      (hasFDerivAt_compactIntegral hK hT hTK hU hf hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hasFDerivAt_compactIntegral hK hT hTK hU hf hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    obtain ⟨V, hV, hUV, hVf⟩ := hf
    have hd : SmoothNear (U ×ˢ K) (partialFirst f) :=
      ⟨V, hV, hUV, (hVf.fderiv_of_isOpen hV (by simp)).clm_comp contDiffOn_const⟩
    exact (ih hd).congr fun x hx => (hasFDerivAt_compactIntegral hK hT hTK hU ⟨V, hV, hUV, hVf⟩ hx).fderiv

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] in
public theorem isOpen_segmentDomain {K : Set A} (hK : IsCompact K)
    {U : Set (E × A)} (hU : IsOpen U) :
    IsOpen {x : E | ∀ t ∈ K, (x, t) ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V, W, hV, _, hxV, hW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) hK hU (by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      obtain rfl := mem_singleton_iff.mp hy
      exact hx t ht)
  exact Filter.mem_of_superset (hV.mem_nhds (hxV rfl)) fun y hy t ht => hVW ⟨hy, hW ht⟩

end ParameterIntegral

private def projectMap (n : Point d) : Point d →L[ℝ] Point d :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n

private theorem projectMap_apply (n v : Point d) : projectMap n v = project n v := rfl

public theorem inner_basis_left (i : Fin d) (v : Point d) : inner ℝ (basis i) v = v i := by
  simp [basis, EuclideanSpace.inner_single_left]

public theorem project_symmetric (n v w : Point d) :
    inner ℝ v (project n w) = inner ℝ (project n v) w := by
  simp only [project, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v n]
  ring

public theorem norm_unit_inner (n : Point d) (hn : ‖n‖ = 1) : inner ℝ n n = 1 := by
  simp [hn]

private theorem leafMap_hasFDerivAt (n s : Point d) (a : ℝ) (x : Point d) :
    HasFDerivAt
      (fun y => (y + (a - inner ℝ y n) • n + s, a - inner ℝ y n))
      ((projectMap n).prod (-innerSL ℝ n)) x := by
  have h : HasFDerivAt (fun y => a - inner ℝ y n) (-innerSL ℝ n) x := by
    have he : (fun y => a - inner ℝ y n) = (fun y => a - (innerSL ℝ n) y) := by
      funext y
      exact congrArg (a - ·) (real_inner_comm n y)
    rw [he]
    exact (innerSL ℝ n).hasFDerivAt.const_sub a
  have he : (-(innerSL ℝ n)).smulRight n = -(innerSL ℝ n).smulRight n := by
    ext v j
    simp
  simpa only [projectMap, he, sub_eq_add_neg, Pi.add_apply, id_eq] using
    (((hasFDerivAt_id x).add (h.smul_const n)).add_const s).prodMk h

private theorem leafMap_derivCoord (n s : Point d) (a : ℝ)
    {f : LiftFunction d m} {x : Point d}
    (hf : DifferentiableAt ℝ f (x + (a - inner ℝ x n) • n + s, a - inner ℝ x n)) (i : Fin d) :
    derivCoord i (liftLeaf n a s f) x =
      liftDeriv n i f (x + (a - inner ℝ x n) • n + s, a - inner ℝ x n) := by
  unfold derivCoord liftLeaf
  have h := (hf.hasFDerivAt.comp x (leafMap_hasFDerivAt n s a x)).fderiv
  change fderiv ℝ (fun y => f (y + (a - inner ℝ y n) • n + s, a - inner ℝ y n)) x = _ at h
  rw [h]
  simp [liftDeriv, projectMap_apply, ← inner_basis_left i n, real_inner_comm n (basis i)]

private def rowForm (G : Fin d → Field d m) (x : Point d) : Point d →L[ℝ] Value m :=
  ∑ i, (innerSL ℝ (basis i)).smulRight (G i x)

private theorem rowForm_apply (G : Fin d → Field d m) (x v : Point d) :
    rowForm G x v = ∑ i, v i • G i x := by
  simp [rowForm, inner_basis_left]

private theorem rowForm_basis (G : Fin d → Field d m) (x : Point d) (i : Fin d) :
    rowForm G x (basis i) = G i x := by
  classical
  simp [rowForm_apply, basis, eq_comm (b := i)]

private theorem rowForm_curl {G : Fin d → Field d m} {x : Point d}
    (hG : DifferentiableAt ℝ (rowForm G) x)
    (hcurl : ∀ i j, derivCoord i (G j) x = derivCoord j (G i) x)
    (v w : Point d) : fderiv ℝ (rowForm G) x v w = fderiv ℝ (rowForm G) x w v := by
  have hb (i j : Fin d) :
      fderiv ℝ (rowForm G) x (basis i) (basis j) = derivCoord i (G j) x := by
    have h := (ContinuousLinearMap.apply ℝ (Value m) (basis j)).hasFDerivAt.comp x hG.hasFDerivAt
    have he : (fun y => rowForm G y (basis j)) = G j := funext fun y => rowForm_basis G y j
    change HasFDerivAt (fun y => rowForm G y (basis j)) _ x at h
    rw [he] at h
    rw [derivCoord, h.fderiv]
    rfl
  rw [← sum_basis v, ← sum_basis w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hb, hb, hcurl i j, smul_comm]

/-- The segment primitive on a physical leaf uses only the projected curl and
the horizontal Dirichlet trace. SZ16 L804–813 and SZ17 L560–585. -/
private theorem projectedLeaf_of_structure (hstructure : LiftProjectedStructure.Stmt) :
    LiftProjectedLeaf.Stmt := by
  classical
  intro d m bc n hn F hF hmem henergy a s
  obtain ⟨hcurl, _, htrace⟩ := hstructure d m bc n hn F hF hmem henergy
  let S : Set (Point d) := {x | inner ℝ x n ≤ a}
  let p : Point d := a • n
  let z := fun x : Point d => (x + (a - inner ℝ x n) • n + s, a - inner ℝ x n)
  let G := fun i => liftLeaf n a s (F i)
  let form := rowForm G
  have hz (x : Point d) (hx : x ∈ S) : z x ∈ cylinder d := sub_nonneg.mpr hx
  have hpa : inner ℝ p n = a := by
    simp [p, real_inner_smul_left, hn]
  have hp : p ∈ S := hpa.le
  have hconv : Convex ℝ S := by
    have he : S = (innerSL ℝ n) ⁻¹' Iic a := by
      ext x
      simp [S, real_inner_comm x n]
    rw [he]
    exact (convex_Iic a).linear_preimage (innerSL ℝ n).toLinearMap
  have hunique : UniqueDiffOn ℝ S := by
    apply uniqueDiffOn_convex hconv
    refine ⟨(a - 1) • n, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hcont : Continuous (fun x : Point d => inner ℝ x n) := by
      simp_rw [real_inner_comm n]
      exact (innerSL ℝ n).continuous
    have hpt : (a - 1) • n ∈ {x | inner ℝ x n < a} := by
      change inner ℝ ((a - 1) • n) n < a
      simp [real_inner_smul_left, hn]
    exact Filter.mem_of_superset ((isOpen_lt hcont continuous_const).mem_nhds hpt)
      (fun x hx => show x ∈ S from le_of_lt hx)
  choose U hU hsub hdiff using fun i => (hF i).1
  let V : Set (Point d) := z ⁻¹' (⋂ i, U i)
  have hzsm : ContDiff ℝ ∞ z := by
    have ht : ContDiff ℝ ∞ (fun x => a - inner ℝ x n) := by
      simp_rw [real_inner_comm n]
      exact contDiff_const.sub (innerSL ℝ n).contDiff
    exact ((contDiff_id.add (ht.smul contDiff_const)).add contDiff_const).prodMk ht
  have hV : IsOpen V := (isOpen_iInter_of_finite hU).preimage hzsm.continuous
  have hSV : S ⊆ V := fun x hx => mem_iInter.mpr fun i => hsub i (hz x hx)
  have hform : ContDiffOn ℝ ∞ form V := by
    apply ContDiffOn.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ _ _ (innerSL ℝ (basis i))).contDiff.comp_contDiffOn
      ((hdiff i).comp hzsm.contDiffOn (fun x hx => mem_iInter.mp (show z x ∈ ⋂ i, U i from hx) i))
  have hsymm (x : Point d) (hx : x ∈ S) (v w : Point d) :
      fderiv ℝ form x v w = fderiv ℝ form x w v := by
    apply rowForm_curl ((hform.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hSV hx)))
    intro i j
    rw [leafMap_derivCoord n s a (smoothNear_at (hF j).1 (hz x hx) |>.differentiableAt (by simp)),
        leafMap_derivCoord n s a (smoothNear_at (hF i).1 (hz x hx) |>.differentiableAt (by simp))]
    exact hcurl i j (z x).1 (z x).2 (hz x hx)
  let Γ := fun y : Point d × ℝ => AffineMap.lineMap p y.1 y.2
  let W : Set (Point d) := {x | ∀ t ∈ Icc (0 : ℝ) 1, Γ (x, t) ∈ V}
  have hΓ : ContDiff ℝ ∞ Γ := by
    simp only [Γ, AffineMap.lineMap_apply_module]
    fun_prop
  have hW : IsOpen W := isOpen_segmentDomain isCompact_Icc (hV.preimage hΓ.continuous)
  have hSW : S ⊆ W := fun x hx t ht => hSV (hconv.lineMap_mem hp hx ht)
  let u : Field d m := fun x => ∫ᶜ y in Path.segment p x, form y
  have hu : SmoothNear S u := by
    refine ⟨W, hW, hSW, ?_⟩
    simp only [u, curveIntegral_segment, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    apply smooth_compactIntegral (f := fun y => form (Γ y) (y.1 - p))
      (μ := volume) isCompact_Icc measurableSet_Icc subset_rfl hW
    refine ⟨Γ ⁻¹' V, hV.preimage hΓ.continuous, fun y hy => hy.1 y.2 hy.2, ?_⟩
    exact ((hform.comp hΓ.contDiffOn (fun _ hy => hy))).clm_apply
      (contDiff_fst.sub contDiff_const).contDiffOn
  refine ⟨u, hu, ?_, ?_⟩
  · intro i x hx
    have h := hconv.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (fun y hy => ((hform.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hSV hy))).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy v _ w _ => hsymm y hy v w) hp hx
    rw [derivCoord, ← fderivWithin_eq_fderiv (hunique x hx)
      ((smoothNear_at hu hx).differentiableAt (by simp)), h.fderivWithin (hunique x hx)]
    exact rowForm_basis G x i
  · intro hbc x hx
    have ht : inner ℝ (x - p) n = 0 := by rw [inner_sub_left, hx, hpa, sub_self]
    have hproj : project n (x - p) = x - p := by
      simp [project, real_inner_comm (x - p) n, ht]
    have hzero (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : form (Γ (x, t)) (x - p) = 0 := by
      have hpt : inner ℝ (Γ (x, t)) n = a := by
        simp [Γ, AffineMap.lineMap_apply_module, inner_add_left, real_inner_smul_left, hx, hpa]
        ring
      have hsum : (∑ i, (x - p) i • project n (basis i)) = x - p := by
        simp_rw [← projectMap_apply, ← map_smul, ← map_sum, sum_basis, projectMap_apply, hproj]
      rw [← hsum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, rowForm_apply]
      simpa only [G, liftLeaf, hpt, sub_self, zero_smul, add_zero, smul_zero] using
        congrArg (fun v : Value m => (x - p) i • v) (htrace hbc i (Γ (x, t) + s))
    rw [show u x = ∫ t in 0..1, form (Γ (x, t)) (x - p) from curveIntegral_segment _ _ _,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero

private theorem cylinder_eq_prod (d : ℕ) :
    cylinder d = (univ : Set (Point d)) ×ˢ Ici (0 : ℝ) := by
  ext x
  simp [cylinder]

public theorem cylinder_uniqueDiff (d : ℕ) : UniqueDiffOn ℝ (cylinder d) := by
  rw [cylinder_eq_prod]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

public theorem sliceSmooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} (hf : SmoothNear (cylinder d) f) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => f (x, t)) := by
  obtain ⟨U, hU, hsub, hdiff⟩ := hf
  exact contDiffOn_univ.mp
    (hdiff.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => hsub (show (x, t) ∈ cylinder d from ht)))

public theorem smoothNear_direction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} (hf : SmoothNear (cylinder d) f) (w : Point d × ℝ) :
    SmoothNear (cylinder d) (fun x => fderiv ℝ f x w) := by
  obtain ⟨U, hU, hsub, hdiff⟩ := hf
  exact ⟨U, hU, hsub, (hdiff.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩

private theorem periodic_direction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} (hf : SmoothNear (cylinder d) f)
    (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t))) (w : Point d × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Periodic (fun θ => fderiv ℝ f (θ, t) w) := by
  intro θ k
  have hEq : EqOn (fun x => f (x + (lattice k, 0))) f (cylinder d) := by
    rintro ⟨x, u⟩ hu
    change 0 ≤ u at hu
    simpa using hp u hu x k
  have h₁ := (smoothNear_at hf (show (θ, t) ∈ cylinder d from ht)).differentiableAt (by simp)
  have h₂ := (smoothNear_at hf
    (show ((θ, t) + (lattice k, 0)) ∈ cylinder d by simpa [cylinder] using ht)).differentiableAt
    (by simp)
  have hD := fderivWithin_congr' (𝕜 := ℝ) hEq (show (θ, t) ∈ cylinder d from ht)
  have hd : DifferentiableAt ℝ (fun x => f (x + (lattice k, 0))) (θ, t) :=
    h₂.comp (θ, t) (differentiableAt_id.add_const _)
  rw [fderivWithin_eq_fderiv (cylinder_uniqueDiff d ⟨θ, t⟩ ht) hd,
    fderivWithin_eq_fderiv (cylinder_uniqueDiff d ⟨θ, t⟩ ht) h₁,
    fderiv_comp_add_right] at hD
  simpa using congrArg (fun A : (Point d × ℝ) →L[ℝ] G => A w) hD

public theorem phase_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} {θ : Point d} {t : ℝ}
    (hf : DifferentiableAt ℝ f (θ, t)) (v : Point d) :
    fderiv ℝ (fun x => f (x, t)) θ v = fderiv ℝ f (θ, t) (v, 0) := by
  have hi : HasFDerivAt (fun x : Point d => (x, t)) (ContinuousLinearMap.inl ℝ (Point d) ℝ) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  have h := hf.hasFDerivAt.comp θ hi
  change HasFDerivAt (fun x => f (x, t)) _ θ at h
  rw [h.fderiv]
  rfl

public theorem depth_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} {θ : Point d} {t : ℝ} (hf : DifferentiableAt ℝ f (θ, t)) :
    HasDerivAt (fun s => f (θ, s)) (fderiv ℝ f (θ, t) (0, 1)) t := by
  have h := hf.hasFDerivAt.comp t ((hasFDerivAt_const θ t).prodMk (hasFDerivAt_id t))
  exact h.hasDerivAt

public theorem cylinder_measure_restrict (d : ℕ) :
    cylinderMeasure d = volume.restrict (cell d ×ˢ Ioi (0 : ℝ)) := by
  rw [cylinderMeasure, torus, MeasureTheory.Measure.volume_eq_prod, Measure.prod_restrict]

public theorem cell_measurable (d : ℕ) : MeasurableSet (cell d) := by
  rw [show cell d = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Ico (0 : ℝ) 1 by
    ext x
    simp [cell]]
  exact MeasurableSet.iInter fun i => (EuclideanSpace.proj i).continuous.measurable measurableSet_Ico

private theorem cell_covered (d : ℕ) :
    ∃ K : Set (Point d), IsCompact K ∧ cell d ⊆ K := by
  let K := (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1)
  have h : IsCompact K :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  exact ⟨K, h, fun x hx => mem_univ_pi.mpr fun i => Ico_subset_Icc_self (hx i)⟩

private theorem compactDepth_memLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} (hf : ContinuousOn f (cylinder d))
    {R : ℝ} (hR : ∀ θ t, R < t → f (θ, t) = 0) (p : ℝ≥0∞) :
    MemLp f p (cylinderMeasure d) := by
  obtain ⟨K, hK, hcell⟩ := cell_covered d
  let L := K ×ˢ Icc (0 : ℝ) R
  have hL : IsCompact L := hK.prod isCompact_Icc
  have hLC : L ⊆ cylinder d := fun _ h => h.2.1
  have hmeas : AEStronglyMeasurable f ((volume : Measure (Point d × ℝ)).restrict L) :=
    (hf.mono hLC).aestronglyMeasurable hL.measurableSet
  obtain ⟨B, hB⟩ := hL.bddAbove_image (hf.mono hLC).norm
  let : IsFiniteMeasure ((volume : Measure (Point d × ℝ)).restrict L) :=
    ⟨by simpa [hL.measurableSet] using hL.measure_lt_top (μ := volume)⟩
  have hb : MemLp f p ((volume : Measure (Point d × ℝ)).restrict L) :=
    (memLp_top_of_bound hmeas B (ae_restrict_mem hL.measurableSet |>.mono fun x hx =>
      hB (mem_image_of_mem _ hx))).mono_exponent le_top
  rw [cylinder_measure_restrict]
  let T := cell d ×ˢ Ioi (0 : ℝ)
  have hT : MeasurableSet T := (cell_measurable d).prod measurableSet_Ioi
  have hind := (memLp_indicator_iff_restrict hL.measurableSet).mpr hb
  have hm : MemLp (L.indicator f) p (volume.restrict T) := hind.mono_measure Measure.restrict_le_self
  refine MemLp.ae_eq ?_ hm
  filter_upwards [ae_restrict_mem hT] with x hx
  by_cases hxL : x ∈ L
  · exact indicator_of_mem hxL _
  · rw [indicator_of_notMem hxL]
    exact (hR x.1 x.2 (lt_of_not_ge (fun h => hxL ⟨hcell hx.1, hx.2.le, h⟩))).symm

private theorem energy_pair_zero {bc : BoundaryCondition} {n : Point d} (P : LiftLp d m)
    (hP : ∀ v : LiftFunction d m, LiftTest bc v →
      ∀ h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d),
      inner ℝ (h.toLp _) P = 0) {W : LiftLp d m} (hW : W ∈ liftEnergySpace bc n) :
    inner ℝ W P = 0 := by
  let L : LiftLp d m →L[ℝ] ℝ := innerSL ℝ P
  have hspan : Submodule.span ℝ {w | ∃ v : LiftFunction d m, LiftTest bc v ∧
        ∃ h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d),
          w = h.toLp _} ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, h, rfl⟩
    exact (real_inner_comm _ _).trans (hP v hv h)
  exact (real_inner_comm _ _).trans
    ((Submodule.topologicalClosure_minimal _ hspan L.isClosed_ker hW) : L W = 0)

private theorem smoothNear_continuousOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} (hf : SmoothNear (cylinder d) f) : ContinuousOn f (cylinder d) :=
  fun _ hx => (smoothNear_at hf hx).continuousAt.continuousWithinAt

private theorem zero_direction_of_depth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Point d × ℝ → G} {R : ℝ} (hR : ∀ θ t, R < t → f (θ, t) = 0)
    {z : Point d × ℝ} (hz : R < z.2) (v : Point d × ℝ) : fderiv ℝ f z v = 0 := by
  have he : f =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with x hx
    exact hR x.1 x.2 hx
  simp [he.fderiv_eq]

private theorem phase_direction_mean {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : Point d → G} (hf : TorusSmooth f) (v : Point d) :
    Integrable (fun x => fderiv ℝ f x v) (torus d) ∧
      average (fun x => fderiv ℝ f x v) = 0 := by
  classical
  have h (i : Fin d) := TorusAverageDeriv.proof d f hf i
  have hsum (x : Point d) : fderiv ℝ f x v = ∑ i, v i • derivCoord i f x := by
    conv_lhs => rw [← sum_basis v]
    simp [derivCoord]
  simp_rw [hsum]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1.smul _), ?_⟩
  change (∫ y, ∑ i, (fun x => v i • derivCoord i f x) y ∂torus d) = 0
  rw [integral_finsetSum (f := fun i x => v i • derivCoord i f x) _
    (fun i _ => (h i).1.smul _)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_smul]
  exact smul_eq_zero_of_right _ (h i).2

private theorem cylinder_integral_liftDeriv {f : Point d × ℝ → ℝ}
    (hf : SmoothNear (cylinder d) f) (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t)))
    {R : ℝ} (hR : ∀ θ t, R < t → f (θ, t) = 0) (n : Point d) (i : Fin d) :
    (∫ z, liftDeriv n i f z ∂cylinderMeasure d) =
      n i * average (fun θ => f (θ, 0)) := by
  let : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩
  let A := fun z => fderiv ℝ f z (project n (basis i), 0)
  let B := fun z => fderiv ℝ f z (0, 1)
  have hA : Integrable A (cylinderMeasure d) :=
    memLp_one_iff_integrable.mp (compactDepth_memLp
      (smoothNear_continuousOn (smoothNear_direction hf _))
      (fun θ t ht => zero_direction_of_depth hR (z := (θ, t)) ht _) 1)
  have hB : Integrable B (cylinderMeasure d) :=
    memLp_one_iff_integrable.mp (compactDepth_memLp
      (smoothNear_continuousOn (smoothNear_direction hf _))
      (fun θ t ht => zero_direction_of_depth hR (z := (θ, t)) ht _) 1)
  have hD : liftDeriv n i f = fun z => A z - n i * B z := by
    funext z
    change fderiv ℝ f z (project n (basis i), -n i) = _
    calc
      _ = fderiv ℝ f z ((project n (basis i), 0) - n i • ((0 : Point d), (1 : ℝ))) := by
        congr 1
        ext <;> simp [Prod.sub_def, Prod.smul_mk]
      _ = _ := by rw [map_sub, map_smul]; rfl
  have hA0 : (∫ z, A z ∂cylinderMeasure d) = 0 := by
    rw [cylinderMeasure, integral_prod_symm _ hA]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have he (θ : Point d) := phase_derivative
      ((smoothNear_at hf (show (θ, t) ∈ cylinder d from ht.le)).differentiableAt (by simp))
      (project n (basis i))
    simpa only [A, ← he, average, Pi.zero_apply] using
      (phase_direction_mean ⟨sliceSmooth hf ht.le, hp t ht.le⟩ (project n (basis i))).2
  have hB0 : (∫ z, B z ∂cylinderMeasure d) = -average (fun θ => f (θ, 0)) := by
    rw [cylinderMeasure, integral_prod _ hB, average, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hB.prod_right_ae] with θ hθ
    have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        HasDerivAt (fun s => f (θ, s)) (B (θ, t)) t :=
      depth_derivative ((smoothNear_at hf (show (θ, t) ∈ cylinder d from ht)).differentiableAt
        (by simp))
    have hz : Tendsto (fun t => f (θ, t)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop R] with t ht using (hR θ t ht).symm
    simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hθ hz
  rw [hD, integral_sub hA (hB.const_mul _), integral_const_mul, hA0, hB0]
  ring

private def rowProbe (i : Fin d) : Value m →L[ℝ] Vec (Fin d × Fin m) := by
  classical
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => if j.1 = i then PiLp.proj 2 (fun _ : Fin m => ℝ) j.2 else 0)

private theorem stack_inner_probe (F : Fin d → LiftFunction d m) (i : Fin d)
    (w : Value m) (z : Point d × ℝ) :
    inner ℝ (liftStack F z) (rowProbe i w) = inner ℝ (F i z) w := by
  classical
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, rowProbe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, liftStack, vec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem stack_pairing {F : Fin d → LiftFunction d m}
    (hF : MemLp (liftStack F) 2 (cylinderMeasure d)) {P : Point d × ℝ → Vec (Fin d × Fin m)}
    (hP : MemLp P 2 (cylinderMeasure d)) :
    inner ℝ (hF.toLp _) (hP.toLp _) = ∫ z, inner ℝ (liftStack F z) (P z) ∂cylinderMeasure d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hP.coeFn_toLp] with z hz hz'
  rw [hz, hz']

private theorem pair_liftDeriv {f ψ : LiftFunction d m}
    (hf : SmoothNear (cylinder d) f) (hψ : SmoothNear (cylinder d) ψ)
    (hfp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t)))
    (hψp : ∀ t ≥ 0, Periodic (fun θ => ψ (θ, t)))
    {R : ℝ} (hR : ∀ θ t, R < t → ψ (θ, t) = 0) (n : Point d) (i : Fin d) :
    (∫ z, inner ℝ (liftDeriv n i f z) (ψ z) ∂cylinderMeasure d) +
      (∫ z, inner ℝ (f z) (liftDeriv n i ψ z) ∂cylinderMeasure d) =
      n i * average (fun θ => inner ℝ (f (θ, 0)) (ψ (θ, 0))) := by
  let g := fun z => inner ℝ (f z) (ψ z)
  have hg : SmoothNear (cylinder d) g := by
    obtain ⟨U, hU, hUsub, hUf⟩ := hf
    obtain ⟨V, hV, hVsub, hVψ⟩ := hψ
    exact ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hUsub hx, hVsub hx⟩,
      (hUf.mono inter_subset_left).inner ℝ (hVψ.mono inter_subset_right)⟩
  have hgp (t : ℝ) (ht : 0 ≤ t) : Periodic (fun θ => g (θ, t)) := by
    intro θ k
    simp [g, hfp t ht θ k, hψp t ht θ k]
  have hgr : ∀ θ t, R < t → g (θ, t) = 0 := fun θ t ht => by simp [g, hR θ t ht]
  have ha : Integrable (fun z => inner ℝ (liftDeriv n i f z) (ψ z)) (cylinderMeasure d) :=
    memLp_one_iff_integrable.mp (compactDepth_memLp (R := R)
      ((smoothNear_continuousOn (smoothNear_direction hf _)).inner (smoothNear_continuousOn hψ))
      (fun θ t ht => by simp [hR θ t ht]) 1)
  have hb : Integrable (fun z => inner ℝ (f z) (liftDeriv n i ψ z)) (cylinderMeasure d) :=
    memLp_one_iff_integrable.mp (compactDepth_memLp (R := R)
      ((smoothNear_continuousOn hf).inner (smoothNear_continuousOn (smoothNear_direction hψ _)))
      (fun θ t ht => by simp [liftDeriv, zero_direction_of_depth hR (z := (θ, t)) ht]) 1)
  rw [← integral_add ha hb, ← cylinder_integral_liftDeriv hg hgp hgr n i]
  apply integral_congr_ae
  have hAe : ∀ᵐ z ∂cylinderMeasure d, z ∈ cylinder d := by
    rw [cylinder_measure_restrict]
    exact (ae_restrict_mem ((cell_measurable d).prod measurableSet_Ioi)).mono fun _ h => h.2.le
  filter_upwards [hAe] with z hz
  simp only [liftDeriv, g]
  rw [((smoothNear_at hf hz).differentiableAt (by simp) |>.hasFDerivAt.inner ℝ
    ((smoothNear_at hψ hz).differentiableAt (by simp)).hasFDerivAt).fderiv]
  simp [add_comm]

private theorem smoothNear_sub {f g : LiftFunction d m} (hf : SmoothNear (cylinder d) f)
    (hg : SmoothNear (cylinder d) g) : SmoothNear (cylinder d) (fun z => f z - g z) := by
  obtain ⟨U, hU, hsub, hUf⟩ := hf
  obtain ⟨V, hV, hsub', hVg⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hsub hx, hsub' hx⟩,
    (hUf.mono inter_subset_left).sub (hVg.mono inter_subset_right)⟩

private theorem depth_cut {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f)
    {t : ℝ} (χ : ContDiffBump t) : SmoothNear (cylinder d) (fun z => χ z.2 • f z) := by
  obtain ⟨U, hU, hsub, hUf⟩ := hf
  exact ⟨U, hU, hsub, (χ.contDiff.comp contDiff_snd).contDiffOn.smul hUf⟩

private theorem cell_denseInterior (d : ℕ) : cell d ⊆ closure (interior (cell d)) := by
  have hconv : Convex ℝ (cell d) := by
    rw [show cell d = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Ico (0 : ℝ) 1 by
      ext x; simp [cell]]
    exact convex_iInter fun i => (convex_Ico 0 1).linear_preimage
      (EuclideanSpace.proj i).toLinearMap
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior]
  · exact subset_closure
  · let Q := ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Ioo (0 : ℝ) 1
    have hQ : IsOpen Q :=
      isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
    have hsub : Q ⊆ cell d := fun x hx i => Ioo_subset_Ico_self (mem_iInter.mp hx i)
    exact ⟨vec (fun _ => 1 / 2), interior_maximal hsub hQ (mem_iInter.mpr fun i => by
      change (1 / 2 : ℝ) ∈ Ioo 0 1
      norm_num)⟩

private theorem cylinder_zero_of_ae {f : LiftFunction d m}
    (hc : ContinuousOn f (cylinder d)) (hp : ∀ t ≥ 0, Periodic (fun θ => f (θ, t)))
    (h : f =ᵐ[cylinderMeasure d] 0) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
    f (θ, t) = 0 := by
  let S := cell d ×ˢ Ioi (0 : ℝ)
  have hsub : S ⊆ cylinder d := fun _ h => h.2.le
  have hS : S ⊆ closure (interior S) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Ioi]
    exact prod_mono (cell_denseInterior d) subset_closure
  have he : EqOn f 0 S := Measure.eqOn_of_ae_eq (cylinder_measure_restrict d ▸ h)
    (hc.mono hsub) continuousOn_const hS
  have hpos (t : ℝ) (ht : 0 < t) : f (θ, t) = 0 := by
    obtain ⟨y, hy, k, hyk⟩ := TorusCellRepresentative.proof d θ
    rw [hyk]
    change (fun θ => f (θ, t)) (y + lattice k) = 0
    rw [hp t ht.le y k]
    exact he (show (y, t) ∈ S from ⟨hy, ht⟩)
  have hc' : ContinuousOn (fun u => f (θ, u)) (Ici (0 : ℝ)) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  exact EqOn.of_subset_closure (f := fun u => f (θ, u)) (g := 0)
    (s := Ioi 0) (t := Ici 0) hpos hc' continuousOn_const
    Ioi_subset_Ici_self (by rw [closure_Ioi]) ht

private theorem weak_curl_closed {bc : BoundaryCondition} {n : Point d}
    {F : Fin d → LiftFunction d m} (hs : ∀ i, SmoothNear (cylinder d) (F i))
    (hmem : MemLp (liftStack F) 2 (cylinderMeasure d))
    (henergy : hmem.toLp _ ∈ liftEnergySpace bc n) (i j : Fin d)
    {ψ : LiftFunction d m} (hψ : SmoothNear (cylinder d) ψ)
    (hψp : ∀ t ≥ 0, Periodic (fun θ => ψ (θ, t)))
    {R : ℝ} (hR : ∀ θ t, R < t → ψ (θ, t) = 0)
    (hface : (∀ θ, ψ (θ, 0) = 0) ∨ bc = .dirichlet) :
    (∫ z, inner ℝ (F j z) (liftDeriv n i ψ z) ∂cylinderMeasure d) =
      ∫ z, inner ℝ (F i z) (liftDeriv n j ψ z) ∂cylinderMeasure d := by
  let Q := fun z => rowProbe j (liftDeriv n i ψ z) - rowProbe i (liftDeriv n j ψ z)
  have hd k : ContinuousOn (liftDeriv n k ψ) (cylinder d) :=
    smoothNear_continuousOn (smoothNear_direction hψ _)
  have hdk k θ t (ht : R < t) : liftDeriv n k ψ (θ, t) = 0 :=
    zero_direction_of_depth hR (z := (θ, t)) ht _
  have hQ : MemLp Q 2 (cylinderMeasure d) :=
    compactDepth_memLp (R := R) (((rowProbe j).continuous.comp_continuousOn (hd i)).sub
      ((rowProbe i).continuous.comp_continuousOn (hd j)))
      (fun θ t ht => by simp [hdk _ θ t ht]) 2
  have hpair {G : Fin d → LiftFunction d m} (hG : ∀ k, SmoothNear (cylinder d) (G k))
      (h : MemLp (liftStack G) 2 (cylinderMeasure d)) :
      inner ℝ (h.toLp _) (hQ.toLp _) =
        (∫ z, inner ℝ (G j z) (liftDeriv n i ψ z) ∂cylinderMeasure d) -
        (∫ z, inner ℝ (G i z) (liftDeriv n j ψ z) ∂cylinderMeasure d) := by
    have hin (a b : Fin d) : Integrable (fun z => inner ℝ (G a z) (liftDeriv n b ψ z))
        (cylinderMeasure d) := memLp_one_iff_integrable.mp (compactDepth_memLp (R := R)
          ((smoothNear_continuousOn (hG a)).inner (hd b))
          (fun θ t ht => by simp [hdk b θ t ht]) 1)
    rw [stack_pairing h hQ, ← integral_sub (hin j i) (hin i j)]
    simp_rw [Q, inner_sub_right, stack_inner_probe]
  have hzero := energy_pair_zero (hQ.toLp _) (fun v hv h => by
    have hvs k : SmoothNear (cylinder d) (liftDeriv n k v) := smoothNear_direction hv.1 _
    have hvp k (t : ℝ) (ht : 0 ≤ t) : Periodic (fun θ => liftDeriv n k v (θ, t)) :=
      periodic_direction hv.1 hv.2.1 _ ht
    rw [hpair hvs, sub_eq_zero]
    have a := pair_liftDeriv (hvs j) hψ (hvp j) hψp hR n i
    have b := pair_liftDeriv (hvs i) hψ (hvp i) hψp hR n j
    have hab : (∫ z, inner ℝ (liftDeriv n i (liftDeriv n j v) z) (ψ z) ∂cylinderMeasure d) =
        ∫ z, inner ℝ (liftDeriv n j (liftDeriv n i v) z) (ψ z) ∂cylinderMeasure d := by
      apply integral_congr_ae
      rw [cylinder_measure_restrict]
      filter_upwards [ae_restrict_mem ((cell_measurable d).prod measurableSet_Ioi)] with z hz
      rw [lift_curl_gradient n hv.1 i j (show z ∈ cylinder d from hz.2.le)]
    rw [hab] at a
    have hboundary :
        n i * average (fun θ => inner ℝ (liftDeriv n j v (θ, 0)) (ψ (θ, 0))) =
        n j * average (fun θ => inner ℝ (liftDeriv n i v (θ, 0)) (ψ (θ, 0))) := by
      rcases hface with hψ0 | hbc
      · simp [hψ0, average]
      · have he k θ :
            liftDeriv n k v (θ, 0) = -(n k) • fderiv ℝ v (θ, 0) (0, 1) := by
          have hθ := (smoothNear_at hv.1 (show (θ, (0 : ℝ)) ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))
            ).differentiableAt (by simp)
          have hz := phase_derivative hθ (project n (basis k))
          rw [show (fun y => v (y, 0)) = 0 from funext (hv.2.2.2 hbc), fderiv_zero] at hz
          unfold liftDeriv
          rw [show (project n (basis k), -n k) =
            (project n (basis k), 0) + -(n k) • ((0 : Point d), (1 : ℝ)) by simp [Prod.smul_mk]]
          rw [map_add, map_smul, ← hz]
          simp
        simp_rw [he, real_inner_smul_left, average, integral_const_mul]
        ring
    linarith) henergy
  exact sub_eq_zero.mp ((hpair hs hmem).symm.trans hzero)

private theorem average_smoothNear {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f) :
    SmoothNear (Ici (0 : ℝ)) (fun t => average (fun θ => f (θ, t))) := by
  obtain ⟨K, hK, hcell⟩ := cell_covered d
  obtain ⟨V, hV, hCV, hVs⟩ := hf
  let U : Set ℝ := {t | ∀ θ ∈ K, (θ, t) ∈ V}
  have hU : IsOpen U := isOpen_segmentDomain hK (hV.preimage continuous_swap)
  refine ⟨U, hU, fun t ht θ _ => hCV (show (θ, t) ∈ cylinder d from ht), ?_⟩
  exact smooth_compactIntegral (μ := volume) (f := fun z => f z.swap)
    hK (cell_measurable d) hcell hU
    ⟨Prod.swap ⁻¹' V, hV.preimage continuous_swap, fun z hz => hz.1 z.2 hz.2,
      hVs.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => hz)⟩


public theorem project_unit (n v : Point d) (hn : ‖n‖ = 1) :
    inner ℝ (project n v) n = 0 ∧ project n (project n v) = project n v := by
  have h : inner ℝ (project n v) n = 0 := by
    rw [project, inner_sub_left, real_inner_smul_left, norm_unit_inner n hn,
      real_inner_comm v n]
    ring
  refine ⟨h, ?_⟩
  change project n v - inner ℝ n (project n v) • n = project n v
  rw [real_inner_comm (project n v) n, h, zero_smul, sub_zero]

private theorem projected_test_gradient (n v : Point d) (hn : ‖n‖ = 1)
    (u : LiftFunction d m) (z : Point d × ℝ) :
    (∑ j, project n v j • liftDeriv n j u z) = fderiv ℝ u z (project n v, 0) := by
  simp_rw [liftDeriv, ← liftDirection_basis, ← map_smul, ← map_sum, sum_liftDirection]
  simp [liftDirection, (project_unit n v hn).1, (project_unit n v hn).2]

private theorem cut_zero_ae {X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {f : X → G} {χ : X → ℝ}
    (hχ : ∀ x, 0 ≤ χ x) (hi : Integrable (fun z => inner ℝ (f z) (χ z • f z)) μ)
    (hz : (∫ z, inner ℝ (f z) (χ z • f z) ∂μ) = 0) : (fun z => χ z • f z) =ᵐ[μ] 0 := by
  have h := (integral_eq_zero_iff_of_nonneg (fun z => by
    rw [real_inner_smul_right]
    exact mul_nonneg (hχ z) real_inner_self_nonneg) hi).mp hz
  filter_upwards [h] with x hx
  simpa [real_inner_smul_right, mul_eq_zero, smul_eq_zero] using hx

private theorem curl_green {bc : BoundaryCondition} {n : Point d}
    {F : Fin d → LiftFunction d m} (hF : LiftFluxData F)
    (hmem : MemLp (liftStack F) 2 (cylinderMeasure d))
    (henergy : hmem.toLp _ ∈ liftEnergySpace bc n) (i j : Fin d)
    {ψ : LiftFunction d m} (hψ : SmoothNear (cylinder d) ψ)
    (hψp : ∀ t ≥ 0, Periodic (fun θ => ψ (θ, t)))
    {R : ℝ} (hR : ∀ θ t, R < t → ψ (θ, t) = 0)
    (hface : (∀ θ, ψ (θ, 0) = 0) ∨ bc = .dirichlet) :
    (∫ z, inner ℝ (liftDeriv n i (F j) z - liftDeriv n j (F i) z) (ψ z)
      ∂cylinderMeasure d) =
      n i * average (fun θ => inner ℝ (F j (θ, 0)) (ψ (θ, 0))) -
      n j * average (fun θ => inner ℝ (F i (θ, 0)) (ψ (θ, 0))) := by
  have hint a b : Integrable (fun z => inner ℝ (liftDeriv n a (F b) z) (ψ z))
      (cylinderMeasure d) := memLp_one_iff_integrable.mp (compactDepth_memLp (R := R)
        ((smoothNear_continuousOn (smoothNear_direction (hF b).1 _)).inner (smoothNear_continuousOn hψ))
        (fun θ t ht => by simp [hR θ t ht]) 1)
  simp_rw [inner_sub_left]
  rw [integral_sub (hint i j) (hint j i)]
  linarith [pair_liftDeriv (hF j).1 hψ (hF j).2.1 hψp hR n i,
    pair_liftDeriv (hF i).1 hψ (hF i).2.1 hψp hR n j,
    weak_curl_closed (fun i => (hF i).1) hmem henergy i j hψ hψp hR hface]

private theorem bump_depth_zero {t : ℝ} (χ : ContDiffBump t) {s : ℝ} (hs : t + χ.rOut < s) :
    χ s = 0 := χ.zero_of_le_dist (by rw [Real.dist_eq, abs_of_pos (by linarith [χ.rOut_pos])]; linarith)

private theorem smul_near {f : LiftFunction d m} (hf : SmoothNear (cylinder d) f) (r : ℝ) :
    SmoothNear (cylinder d) (fun z => r • f z) := by
  obtain ⟨U, hU, hs, hd⟩ := hf
  exact ⟨U, hU, hs, hd.const_smul r⟩

private theorem projectedMean_closed {bc : BoundaryCondition} {n : Point d} (hn : ‖n‖ = 1)
    {F : Fin d → LiftFunction d m} (hs : ∀ i, SmoothNear (cylinder d) (F i))
    (hmem : MemLp (liftStack F) 2 (cylinderMeasure d))
    (henergy : hmem.toLp _ ∈ liftEnergySpace bc n) (i : Fin d) (t : ℝ) (ht : 0 ≤ t) :
    average (fun θ => ∑ j, project n (basis i) j • F j (θ, t)) = 0 := by
  classical
  let p := project n (basis i)
  let s := fun (G : Fin d → LiftFunction d m) z => ∑ j, p j • G j z
  let M := fun t => average (fun θ => s F (θ, t))
  let χ : ContDiffBump t := ⟨1, 2, by norm_num, by norm_num⟩
  have hS : SmoothNear (cylinder d) (s F) := by
    choose U hU hs' hd using hs
    refine ⟨⋂ j, U j, isOpen_iInter_of_finite hU, fun z hz => mem_iInter.mpr
      (fun j => hs' j hz), ContDiffOn.sum fun j _ => ?_⟩
    exact ((hd j).mono (iInter_subset _ _)).const_smul _
  have hMc : ContinuousOn M (Ici 0) := by
    obtain ⟨U, _, hsub, hf⟩ := average_smoothNear hS
    exact hf.continuousOn.mono hsub
  let η := fun t => χ t • M t
  have hη : ContinuousOn η (Ici 0) := χ.continuous.continuousOn.smul hMc
  let Q := fun z : Point d × ℝ => ∑ j, p j • rowProbe j (η z.2)
  have hQ : MemLp Q 2 (cylinderMeasure d) := by
    apply compactDepth_memLp (R := t + χ.rOut)
    · have hc : ContinuousOn (fun z : Point d × ℝ => η z.2) (cylinder d) :=
        hη.comp continuous_snd.continuousOn (fun _ h => h)
      exact continuousOn_finsetSum _ fun j _ =>
        ((rowProbe j).continuous.comp_continuousOn hc).const_smul (p j)
    · intro θ u hu
      simp [Q, η, bump_depth_zero χ hu]
  let : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩
  have hpair {G : Fin d → LiftFunction d m} (hG : ∀ i, SmoothNear (cylinder d) (G i))
      (h : MemLp (liftStack G) 2 (cylinderMeasure d)) :
      Integrable (fun u => inner ℝ (average (fun θ => s G (θ, u))) (η u))
        (volume.restrict (Ioi 0)) ∧
      inner ℝ (h.toLp _) (hQ.toLp _) =
        ∫ u in Ioi (0 : ℝ), inner ℝ (average (fun θ => s G (θ, u))) (η u) := by
    have he (z : Point d × ℝ) : inner ℝ (liftStack G z) (Q z) = inner ℝ (s G z) (η z.2) := by
      simp [Q, s, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, stack_inner_probe]
    have hi : Integrable (fun z => inner ℝ (s G z) (η z.2)) (cylinderMeasure d) :=
      memLp_one_iff_integrable.mp (compactDepth_memLp (R := t + χ.rOut)
        (show ContinuousOn (fun z => inner ℝ (s G z) (η z.2)) (cylinder d) by
          have hc : ContinuousOn (fun z : Point d × ℝ => η z.2) (cylinder d) :=
            hη.comp continuous_snd.continuousOn (fun _ h => h)
          have hg : ContinuousOn (s G) (cylinder d) := continuousOn_finsetSum _ fun j _ =>
            (smoothNear_continuousOn (hG j)).const_smul (p j)
          exact hg.inner hc)
        (fun θ u hu => by simp [η, bump_depth_zero χ hu]) 1)
    have he' : (fun u => ∫ θ, inner ℝ (s G (θ, u)) (η u) ∂torus d) =ᵐ[volume.restrict (Ioi 0)]
        fun u => inner ℝ (average (fun θ => s G (θ, u))) (η u) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      obtain ⟨K, hK, hcell⟩ := cell_covered d
      have hi' : Integrable (fun θ => s G (θ, u)) (torus d) :=
        integrable_finsetSum (f := fun j θ => p j • G j (θ, u)) _ fun j _ => by
          have hj : Integrable (fun θ => G j (θ, u)) (torus d) :=
            ((sliceSmooth (hG j) hu.le).continuous.continuousOn.integrableOn_compact
              (μ := volume) hK).mono_set hcell
          exact hj.smul (p j)
      simpa only [average, innerSL_apply_apply, real_inner_comm (η u)] using
        (innerSL ℝ (η u)).integral_comp_comm hi' 
    rw [stack_pairing h hQ]
    simp_rw [he]
    rw [cylinderMeasure, integral_prod_symm _ hi]
    exact ⟨hi.integral_prod_right.congr he', integral_congr_ae he'⟩
  have hzero := energy_pair_zero (hQ.toLp _) (fun u hu h => by
    rw [(hpair (G := fun j => liftDeriv n j u) (fun j => smoothNear_direction hu.1 _) h).2]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have he (θ : Point d) := phase_derivative
      ((smoothNear_at hu.1 (show (θ, v) ∈ cylinder d from hv.le)).differentiableAt (by simp)) p
    have he' : (fun θ => s (fun j => liftDeriv n j u) (θ, v)) =
        (fun θ => fderiv ℝ (fun x => u (x, v)) θ p) :=
      funext fun θ => (projected_test_gradient n (basis i) hn u (θ, v)).trans (he θ).symm
    change inner ℝ (average (fun θ => s (fun j => liftDeriv n j u) (θ, v))) (η v) = 0
    rw [he', (phase_direction_mean ⟨sliceSmooth hu.1 hv.le, hu.2.1 v hv.le⟩ p).2, inner_zero_left])
    henergy
  have hae : η =ᵐ[volume.restrict (Ioi 0)] 0 :=
    cut_zero_ae χ.nonneg' (hpair hs hmem).1 ((hpair hs hmem).2.symm.trans hzero)
  have hη₀ := Measure.eqOn_of_ae_eq hae (hη.mono Ioi_subset_Ici_self)
    continuousOn_const (by rw [interior_Ioi]; exact subset_closure)
  have hηt := hη₀.of_subset_closure hη continuousOn_const Ioi_subset_Ici_self
    (by rw [closure_Ioi]) ht
  simpa [η, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)] using hηt

/-- The weak curl and the Dirichlet face term are closed in projected energy.
AKMP L807–829 and SZ16 L804–813. -/
public theorem LiftProjectedStructure.proof : LiftProjectedStructure.Stmt := by
  classical
  intro d m bc n hn F hF hmem henergy
  have hcurl (i j : Fin d) (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
      liftDeriv n i (F j) (θ, t) = liftDeriv n j (F i) (θ, t) := by
    let r : LiftFunction d m := fun z => liftDeriv n i (F j) z - liftDeriv n j (F i) z
    have hr := smoothNear_sub (smoothNear_direction (hF j).1 (project n (basis i), -n i))
      (smoothNear_direction (hF i).1 (project n (basis j), -n j))
    have hp (u : ℝ) (hu : 0 ≤ u) : Periodic (fun θ => r (θ, u)) := fun θ k => by
      exact congrArg₂ (fun a b : Value m => a - b)
        (periodic_direction (hF j).1 (hF j).2.1 (project n (basis i), -n i) hu θ k)
        (periodic_direction (hF i).1 (hF i).2.1 (project n (basis j), -n j) hu θ k)
    have hpos (μ : ℝ) (hμ : 0 < μ) : r (θ, μ) = 0 := by
      let χ : ContDiffBump μ := ⟨μ / 4, μ / 2, by positivity, by linarith⟩
      let ψ : LiftFunction d m := fun z => χ z.2 • r z
      have hψ : SmoothNear (cylinder d) ψ := depth_cut hr χ
      have hψp (u : ℝ) (hu : 0 ≤ u) : Periodic (fun θ => ψ (θ, u)) := fun θ k => by
        change χ u • r (θ + lattice k, u) = χ u • r (θ, u)
        exact congrArg (χ u • ·) (hp u hu θ k)
      have hR (x : Point d) (u : ℝ) (hu : μ + χ.rOut < u) : ψ (x, u) = 0 := by
        simp [ψ, bump_depth_zero χ hu]
      have hψ0 (x : Point d) : ψ (x, 0) = 0 := by
        have hχ0 : χ 0 = 0 := χ.zero_of_le_dist (by simp [χ, Real.dist_eq, abs_of_pos hμ]; linarith)
        simp [ψ, hχ0]
      have he := curl_green (ψ := ψ) hF hmem henergy i j hψ hψp hR (Or.inl hψ0)
      have hz : (∫ z, inner ℝ (r z) (ψ z) ∂cylinderMeasure d) = 0 := by
        simpa only [hψ0, inner_zero_right, average, integral_zero, mul_zero, sub_self] using he
      have hi : Integrable (fun z => inner ℝ (r z) (ψ z)) (cylinderMeasure d) :=
        memLp_one_iff_integrable.mp (compactDepth_memLp (R := μ + χ.rOut)
          ((smoothNear_continuousOn hr).inner (smoothNear_continuousOn hψ))
          (fun x u hu => by simp [hR x u hu]) 1)
      have hae : ψ =ᵐ[cylinderMeasure d] 0 := cut_zero_ae (fun z => χ.nonneg' z.2) hi hz
      have hh := cylinder_zero_of_ae (smoothNear_continuousOn hψ) hψp hae θ μ hμ.le
      change χ μ • r (θ, μ) = 0 at hh
      simpa only [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul] using hh
    have hc : ContinuousOn (fun u => r (θ, u)) (Ici 0) :=
      (smoothNear_continuousOn hr).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h => h)
    exact sub_eq_zero.mp (EqOn.of_subset_closure (f := fun u => r (θ, u)) (g := 0)
      (s := Ioi 0) (t := Ici 0) hpos hc continuousOn_const Ioi_subset_Ici_self
      (by rw [closure_Ioi]) ht)
  refine ⟨hcurl, projectedMean_closed hn (fun i => (hF i).1) hmem henergy, ?_⟩
  intro hbc i θ
  have hw (j k : Fin d) (x : Point d) :
      n j • F k (x, 0) - n k • F j (x, 0) = 0 := by
    let b : LiftFunction d m := fun z => n j • F k z - n k • F j z
    let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let ψ : LiftFunction d m := fun z => χ z.2 • b z
    have hb : SmoothNear (cylinder d) b :=
      smoothNear_sub (smul_near (hF k).1 (n j)) (smul_near (hF j).1 (n k))
    have hψ : SmoothNear (cylinder d) ψ := depth_cut hb χ
    have hψp (u : ℝ) (hu : 0 ≤ u) : Periodic (fun θ => ψ (θ, u)) := fun θ l => by
      simp [ψ, b, (hF j).2.1 u hu θ l, (hF k).2.1 u hu θ l]
    have hz (y : Point d) : ψ (y, 0) = b (y, 0) := by
      simp [ψ, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
    have he := curl_green (ψ := ψ) hF hmem henergy j k hψ hψp
      (R := 0 + χ.rOut) (fun θ u hu => by simp [ψ, bump_depth_zero χ hu]) (Or.inr hbc)
    have hAe : (fun z => inner ℝ (liftDeriv n j (F k) z - liftDeriv n k (F j) z) (ψ z)) =ᵐ[
        cylinderMeasure d] 0 := by
      rw [cylinder_measure_restrict]
      filter_upwards [ae_restrict_mem ((cell_measurable d).prod measurableSet_Ioi)] with z hz'
      simp [hcurl j k z.1 z.2 hz'.2.le]
    rw [integral_eq_zero_of_ae hAe] at he
    have hin l : Integrable (fun θ => inner ℝ (F l (θ, 0)) (ψ (θ, 0))) (torus d) :=
      ((TorusSmoothData.proof d _ ⟨(sliceSmooth (hF l).1 le_rfl).inner ℝ (sliceSmooth hψ le_rfl),
        fun y p => by simp [(hF l).2.1 0 le_rfl y p, hψp 0 le_rfl y p]⟩).1 []).2
    have hbpair (y : Point d) : inner ℝ (b (y, 0)) (b (y, 0)) =
        n j * inner ℝ (F k (y, 0)) (ψ (y, 0)) - n k * inner ℝ (F j (y, 0)) (ψ (y, 0)) := by
      calc
        _ = inner ℝ (b (y, 0)) (ψ (y, 0)) := by rw [hz]
        _ = _ := by simp only [b, inner_sub_left, real_inner_smul_left]
    have hEq : (∫ y, inner ℝ (b (y, 0)) (b (y, 0)) ∂torus d) = 0 := by
      simp_rw [hbpair]
      rw [integral_sub ((hin k).const_mul _) ((hin j).const_mul _), integral_const_mul,
        integral_const_mul]
      exact he.symm
    have hInt : Integrable (fun y => inner ℝ (b (y, 0)) (b (y, 0))) (torus d) :=
      (((hin k).const_mul (n j)).sub ((hin j).const_mul (n k))).congr
        (Filter.Eventually.of_forall fun y => (hbpair y).symm)
    have hae := cut_zero_ae (χ := fun _ => 1) (by simp)
      (by simpa using hInt) (by simpa using hEq)
    have haeb : (fun y => b (y, 0)) =ᵐ[volume.restrict (cell d)] (0 : Point d → Value m) := by
      unfold torus at hae
      simpa only [one_smul] using hae
    have heq := Measure.eqOn_of_ae_eq haeb
      ((sliceSmooth hb le_rfl).continuous.continuousOn) continuousOn_const (cell_denseInterior d)
    obtain ⟨y, hy, l, hxl⟩ := TorusCellRepresentative.proof d x
    rw [hxl]
    simpa [b, (hF j).2.1 0 le_rfl y l, (hF k).2.1 0 le_rfl y l] using heq hy
  have hn2 : (∑ j, n j * n j) = 1 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using norm_unit_inner n hn
  have hnormal (j : Fin d) :
      F j (θ, 0) = n j • (∑ k, n k • F k (θ, 0)) := by
    calc
      _ = (∑ k, n k * n k) • F j (θ, 0) := by rw [hn2, one_smul]
      _ = ∑ k, n k • (n k • F j (θ, 0)) := by simp [Finset.sum_smul, smul_smul]
      _ = n j • (∑ k, n k • F k (θ, 0)) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [sub_eq_zero.mp (hw k j θ), smul_comm]
  have horth : (∑ j, project n (basis i) j * n j) = 0 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using (project_unit n (basis i) hn).1
  calc
    _ = ∑ j, (project n (basis i) j * n j) • (∑ k, n k • F k (θ, 0)) :=
      Finset.sum_congr rfl fun j _ => by rw [hnormal j, smul_smul]
    _ = 0 := by rw [← Finset.sum_smul, horth, zero_smul]

public theorem LiftProjectedLeaf.proof : LiftProjectedLeaf.Stmt :=
  projectedLeaf_of_structure LiftProjectedStructure.proof

end BoundaryLayers
