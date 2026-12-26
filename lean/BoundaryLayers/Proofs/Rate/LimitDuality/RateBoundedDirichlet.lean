/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Found.Solvability
public import BoundaryLayers.Statements.Lip.Boundary
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Transposition for the effective Dirichlet problem of AKMP L217–225 and
SZ16 L205–218. The smooth boundary supremum estimate is SLN L8384–8394,
and the Green identity uses the outward conormal as in SLN L15954–15961. -/

open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

namespace RateBoundedDirichlet

variable {d m : ℕ} {Ω : Domain d}

public theorem reference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

public theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hΩ, _⟩ := Ω.definingFunction
  rw [hΩ]
  exact isOpen_lt hρ.continuous continuous_const

public theorem finiteSurface (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨C, _, hC⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨r, hr, hcover⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hball : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 r :=
    hae.mono fun x hx _ => hcover hx
  exact ⟨(measure_mono_ae hball).trans_lt
    ((hC _ _ (reference Ω) 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

public theorem bulkLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : SmoothNear (closure Ω.interior) f) :
    MemLp f 2 (bulk Ω) := by
  obtain ⟨U, _, hU, hf⟩ := hf
  have hc := hf.continuousOn.mono hU
  have hK : IsCompact (closure Ω.interior) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure
  let : IsFiniteMeasure (volume.restrict (closure Ω.interior)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.norm
  exact (MemLp.of_bound (p := 2) (hc.aestronglyMeasurable isClosed_closure.measurableSet)
    M ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx =>
      hM (mem_image_of_mem _ hx))).mono_measure (Measure.restrict_mono subset_closure le_rfl)

public theorem surfaceLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Point d → E} (hb : SmoothNear (boundary Ω) b) :
    MemLp b ⊤ (surface Ω) := by
  obtain ⟨U, _, hU, hb⟩ := hb
  have hc := hb.continuousOn.mono hU
  have hK : IsCompact (boundary Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (Ω.bounded.closure.subset frontier_subset_closure)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.norm
  exact memLp_top_of_bound (hc.aestronglyMeasurable isClosed_frontier.measurableSet) M
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx =>
      hM (mem_image_of_mem _ hx))

public theorem innerIntegrable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  exact .of_forall fun x => norm_inner_le_norm _ _

/-- Smooth traces (b/\sqrt{\|b\|^2+\delta^2}) test its surface integral norm. -/
private theorem normingTrace [IsFiniteMeasure (surface Ω)] {b : Field d m}
    (hb : SmoothNear (boundary Ω) b) {K : ℝ}
    (hpair : ∀ v : Field d m, SmoothNear (boundary Ω) v → (∀ x, ‖v x‖ ≤ 1) →
      (∫ x, inner ℝ (b x) (v x) ∂surface Ω) ≤ K) :
    (∫ x, ‖b x‖ ∂surface Ω) ≤ K := by
  have hb' := surfaceLp hb
  have hbi := (hb'.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable (by norm_num)
  apply le_of_forall_pos_le_add
  intro η hη
  let A := (surface Ω).real univ
  let δ := η / (A + 1)
  have hA : 0 ≤ A := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let s := fun x => Real.sqrt (‖b x‖ ^ 2 + δ ^ 2)
  have hs (x) : 0 < s x := Real.sqrt_pos.2 (by positivity)
  have hs_sq (x) : s x ^ 2 = ‖b x‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  let v : Field d m := fun x => (s x)⁻¹ • b x
  have hnorm (x) : ‖b x‖ ≤ s x := by
    nlinarith [sq_nonneg δ, norm_nonneg (b x), (hs x).le, hs_sq x]
  have hv : SmoothNear (boundary Ω) v := by
    obtain ⟨U, hU, hsub, hbU⟩ := hb
    refine ⟨U, hU, hsub, ?_⟩
    have hsq : ContDiffOn ℝ ∞ (fun x => ‖b x‖ ^ 2 + δ ^ 2) U := by
      simpa only [real_inner_self_eq_norm_sq] using
        (hbU.inner ℝ hbU).add (contDiffOn_const (c := δ ^ 2))
    have hsU : ContDiffOn ℝ ∞ s U :=
      hsq.sqrt fun x _ => ne_of_gt (by positivity)
    exact (hsU.inv fun x _ => (hs x).ne').smul hbU
  have hvnorm (x) : ‖v x‖ ≤ 1 := by
    rw [show v x = (s x)⁻¹ • b x by rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs x).le)]
    exact (inv_mul_le_one₀ (hs x)).2 (hnorm x)
  have hbi' : Integrable (fun x => inner ℝ (b x) (v x)) (surface Ω) :=
    innerIntegrable (hb'.mono_exponent le_top) ((surfaceLp hv).mono_exponent le_top)
  have hpoint (x) : ‖b x‖ ≤ inner ℝ (b x) (v x) + δ := by
    have hs_le : s x ≤ ‖b x‖ + δ := by
      apply (sq_le_sq₀ (hs x).le (by positivity : 0 ≤ ‖b x‖ + δ)).1
      rw [hs_sq]
      nlinarith [mul_nonneg (norm_nonneg (b x)) hδ.le]
    rw [show v x = (s x)⁻¹ • b x by rfl, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inv_mul_eq_div, ← sub_le_iff_le_add, le_div_iff₀ (hs x)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs_le) (norm_nonneg (b x)),
      mul_nonneg (sub_nonneg.mpr (hnorm x)) hδ.le]
  calc
    _ ≤ ∫ x, (inner ℝ (b x) (v x) + δ) ∂surface Ω :=
      integral_mono hbi.norm (hbi'.add (integrable_const _)) hpoint
    _ ≤ K + η := by
      rw [integral_add hbi' (integrable_const _), integral_const, smul_eq_mul]
      refine add_le_add (hpair v hv hvnorm) ?_
      change A * (η / (A + 1)) ≤ η
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < A + 1)]
      nlinarith

public theorem constSmooth (H : Tensor d m) : SmoothCoefficients (fun _ => H) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩

public theorem smoothCoeff {S : Set (Point d)} {A : Coeff d m} (hA : SmoothCoefficients A) :
    SmoothCoeffNear S A :=
  fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hA.2 i j α β).contDiffOn⟩

public theorem smoothFlux {U : Set (Point d)} {H : Tensor d m} {v : Field d m}
    (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) (i : Fin d) :
    ContDiffOn ℝ ∞ (flux (fun _ => H) v i) U := by
  refine contDiffOn_euclidean.2 fun α => ?_
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, H i j α β * derivCoord j v x β) U
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    contDiffOn_const.mul ((contDiffOn_euclidean.1
      ((hv.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)) β)

public theorem smoothOp (H : Tensor d m) {S : Set (Point d)} {v : Field d m}
    (hv : SmoothNear S v) : SmoothNear S (ellipticOp (fun _ => H) v) := by
  obtain ⟨U, hU, hS, hv⟩ := hv
  refine ⟨U, hU, hS, (ContDiffOn.sum fun i _ => ?_).neg⟩
  exact ((smoothFlux (H := H) hU hv i).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private def traceFlux (Ω : Domain d) (H : Tensor d m) (v : Field d m) : Field d m :=
  fun x => conormal (fun _ => H) (Ω.normal x) v x

private theorem smoothTraceFlux (H : Tensor d m) {v : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) : SmoothNear (boundary Ω) (traceFlux Ω H v) := by
  obtain ⟨U, hU, hKU, hv⟩ := hv
  obtain ⟨V, hV, hBV, hn⟩ := Ω.smoothNormal
  refine ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hKU (frontier_subset_closure hx), hBV hx⟩, ?_⟩
  change ContDiffOn ℝ ∞ (fun x => ∑ i, Ω.normal x i • flux (fun _ => H) v i x) (U ∩ V)
  exact ContDiffOn.sum fun i _ => (((contDiffOn_euclidean.1 hn) i).mono inter_subset_right).smul
    ((smoothFlux (H := H) hU hv i).mono inter_subset_left)

private theorem gradTranspose (H : Tensor d m) (v w : Field d m) (x : Point d) :
    gradientPair (adjoint (fun _ => H)) (gradVec v) (gradVec w) x =
      gradientPair (fun _ => H) (gradVec w) (gradVec v) x := by
  let f (a b : Fin d × Fin m) :=
    H a.1 b.1 a.2 b.2 * derivCoord a.1 v x a.2 * derivCoord b.1 w x b.2
  calc
    _ = ∑ b, ∑ a, f a b := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        adjoint, Matrix.transpose_apply, gradVec, Fintype.sum_prod_type]
      simp only [vec, f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ a, ∑ b, f a b := Finset.sum_comm
    _ = _ := by
      simp only [gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        gradVec, vec, Fintype.sum_prod_type, f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring

private theorem greenD (hd : 2 ≤ d) (H : Tensor d m) {v w : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) (hzero : EqOn v 0 (boundary Ω))
    {g : Field d m} (hw : ClassicalDirichlet Ω (fun _ => H) g w) :
    (∫ x, inner ℝ (traceFlux Ω (fun i j => (H j i).transpose) v x) (g x) ∂surface Ω) =
      -(∫ x, inner ℝ (ellipticOp (adjoint (fun _ => H)) v x) (w x) ∂bulk Ω) := by
  let Hs : Tensor d m := fun i j => (H j i).transpose
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hbulk : ∀ᵐ x ∂bulk Ω, x ∈ Ω.interior := ae_restrict_mem (domainOpen Ω).measurableSet
  have hp := (DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    (fun _ => H) w v (smoothCoeff (constSmooth H)) hw.1 hv (.inl Ω.bounded)).2.2.2
  have ha := (DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    (fun _ => Hs) v w (smoothCoeff (constSmooth Hs)) hv hw.1 (.inl Ω.bounded)).2.2.2
  have hpF : (∫ x, inner ℝ (ellipticOp (fun _ => H) w x) (v x) ∂bulk Ω) = 0 := by
    rw [← integral_zero (μ := bulk Ω) (G := ℝ)]
    exact integral_congr_ae (hbulk.mono fun x hx => by simp [hw.2.1 hx])
  have hpB : (∫ x, inner ℝ (traceFlux Ω H w x) (v x) ∂surface Ω) = 0 := by
    rw [← integral_zero (μ := surface Ω) (G := ℝ)]
    exact integral_congr_ae (hae.mono fun x hx => by simp [hzero hx])
  have haB : (∫ x, inner ℝ (traceFlux Ω Hs v x) (w x) ∂surface Ω) =
      ∫ x, inner ℝ (traceFlux Ω Hs v x) (g x) ∂surface Ω :=
    integral_congr_ae (hae.mono fun x hx => by simp only [hw.2.2 hx])
  change (∫ x, gradientPair (fun _ => H) (gradVec w) (gradVec v) x ∂bulk Ω) = _ at hp
  change _ = (∫ x, inner ℝ (ellipticOp (fun _ => H) w x) (v x) ∂bulk Ω) +
    ∫ x, inner ℝ (traceFlux Ω H w x) (v x) ∂surface Ω at hp
  change (∫ x, gradientPair (adjoint (fun _ => H)) (gradVec v) (gradVec w) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp (adjoint (fun _ => H)) v x) (w x) ∂bulk Ω) +
      ∫ x, inner ℝ (traceFlux Ω Hs v x) (w x) ∂surface Ω at ha
  simp_rw [gradTranspose, hp, hpF, hpB, haB] at ha
  linarith

private theorem traceBound (hclass : RateClassicalDirichlet.Stmt)
    (hlip : LipDirichletBoundary.Stmt) (Ω : Domain d) (H : Tensor d m) (ell : ℝ)
    (hd : 2 ≤ d) (hell : Elliptic ell (fun _ => H)) :
    ∃ C > 0, ∀ v : Field d m, SmoothNear (closure Ω.interior) v →
      EqOn v 0 (boundary Ω) →
      (∫ x, ‖traceFlux Ω (fun i j => (H j i).transpose) v x‖ ∂surface Ω) ≤
        C * ∫ x, ‖ellipticOp (adjoint (fun _ => H)) v x‖ ∂bulk Ω := by
  let : IsFiniteMeasure (surface Ω) := finiteSurface Ω hd
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  obtain ⟨C, hC, hlip⟩ := hlip Ω ell (fun _ => H) hd hell (constSmooth H)
  refine ⟨C, hC, ?_⟩
  intro v hv hz
  apply normingTrace (smoothTraceFlux _ hv)
  intro g hg hgn
  obtain ⟨w, hw, _⟩ := hclass Ω (fun _ => H) ell g hd hell (smoothCoeff (constSmooth H)) hg
  have hw' : ClassicalDirichlet Ω (oscillating (fun _ => H) 1) g w := hw
  obtain ⟨hgLp, hwLp, hwp⟩ := hlip 1 g w one_pos hw'
  have hgLp' : lpNorm g ⊤ (surface Ω) ≤ 1 := by
    by_cases hμ : surface Ω = 0
    · simp [hμ]
    · let : NeBot (ae (surface Ω)) := ae_neBot.2 hμ
      rw [lpNorm_exponent_top_eq_essSup hgLp]
      exact essSup_le_of_ae_le _ (.of_forall hgn) (isCoboundedUnder_le_of_le _ (fun _ => norm_nonneg _))
  have hwp' : ∀ᵐ x ∂bulk Ω, ‖w x‖ ≤ C :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono fun x hx =>
      ((hwp x hx).2.2.2.2.1).trans (by simpa using mul_le_mul_of_nonneg_left hgLp' hC.le)
  have hF := bulkLp (smoothOp (fun i j => (H j i).transpose) hv)
  have hFi := hF.integrable (by norm_num)
  rw [greenD hd H hv hz hw, ← integral_neg, ← integral_const_mul]
  refine integral_mono_ae (innerIntegrable hF (hwLp.mono_exponent le_top)).neg
    (hFi.norm.const_mul C) ?_
  filter_upwards [hwp'] with x hx
  calc
    _ ≤ ‖inner ℝ (ellipticOp (adjoint (fun _ => H)) v x) (w x)‖ := neg_le_abs _
    _ ≤ ‖ellipticOp (adjoint (fun _ => H)) v x‖ * ‖w x‖ := norm_inner_le_norm _ _
    _ ≤ _ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

private theorem fluxAdd (H : Tensor d m) {v w : Field d m} {x : Point d}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin d) :
    flux (fun _ => H) (v + w) i x = flux (fun _ => H) v i x + flux (fun _ => H) w i x := by
  ext α
  simp only [flux, derivCoord, fderiv_add hv hw, add_apply,
    vec, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem fluxSmul (H : Tensor d m) (c : ℝ) (v : Field d m) (x : Point d) (i : Fin d) :
    flux (fun _ => H) (c • v) i x = c • flux (fun _ => H) v i x := by
  ext α
  simp only [flux, derivCoord, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    vec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => by ring

private theorem smoothNearAdd {S : Set (Point d)} {v w : Field d m}
    (hv : SmoothNear S v) (hw : SmoothNear S w) : SmoothNear S (v + w) := by
  obtain ⟨U, hU, hSU, hv⟩ := hv
  obtain ⟨V, hV, hSV, hw⟩ := hw
  exact ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hSU hx, hSV hx⟩,
    (hv.mono inter_subset_left).add (hw.mono inter_subset_right)⟩

private def tests (Ω : Domain d) (m : ℕ) : Submodule ℝ (Field d m) where
  carrier := {v | SmoothNear (closure Ω.interior) v ∧ EqOn v 0 (boundary Ω)}
  zero_mem' := ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, fun _ _ => rfl⟩
  add_mem' := by
    rintro v w ⟨hv, hvt⟩ ⟨hw, hwt⟩
    exact ⟨smoothNearAdd hv hw, fun x hx => by simp [hvt hx, hwt hx]⟩
  smul_mem' := by
    rintro c v ⟨⟨U, hU, hKU, hv⟩, hvt⟩
    exact ⟨⟨U, hU, hKU, contDiffOn_const.smul hv⟩, fun x hx => by simp [hvt hx]⟩

private theorem opAdd (H : Tensor d m) {v w : Field d m}
    (hv : SmoothNear (closure Ω.interior) v) (hw : SmoothNear (closure Ω.interior) w) :
    EqOn (ellipticOp (fun _ => H) (v + w))
      (ellipticOp (fun _ => H) v + ellipticOp (fun _ => H) w) (closure Ω.interior) := by
  obtain ⟨U, hU, hKU, hv⟩ := hv
  obtain ⟨V, hV, hKV, hw⟩ := hw
  intro x hx
  have hxU := hKU hx
  have hxV := hKV hx
  have he (i : Fin d) :
      flux (fun _ => H) (v + w) i =ᶠ[𝓝 x]
        flux (fun _ => H) v i + flux (fun _ => H) w i := by
    filter_upwards [hU.mem_nhds hxU, hV.mem_nhds hxV] with y hyU hyV
    exact fluxAdd H
      ((hv.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp))
      ((hw.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)) i
  have hder (i : Fin d) : derivCoord i (flux (fun _ => H) (v + w) i) x =
      derivCoord i (flux (fun _ => H) v i) x + derivCoord i (flux (fun _ => H) w i) x := by
    unfold derivCoord
    rw [(he i).fderiv_eq,
      fderiv_add (((smoothFlux hU hv i).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
        (((smoothFlux hV hw i).contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp))]
    rfl
  simp only [ellipticOp, hder, Finset.sum_add_distrib, Pi.add_apply, neg_add_rev, add_comm]

private theorem opSmul (H : Tensor d m) (c : ℝ) (v : Field d m) :
    ellipticOp (fun _ => H) (c • v) = c • ellipticOp (fun _ => H) v := by
  funext x
  have he (i : Fin d) : flux (fun _ => H) (c • v) i = c • flux (fun _ => H) v i :=
    funext fun y => fluxSmul H c v y i
  simp only [ellipticOp, he, derivCoord, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    ← Finset.smul_sum, smul_neg]

private def force (Ω : Domain d) (H : Tensor d m) : tests Ω m →ₗ[ℝ] Lp (Value m) 2 (bulk Ω) where
  toFun v := (bulkLp (smoothOp H v.property.1)).toLp (ellipticOp (fun _ => H) v)
  map_add' v w := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (bulkLp (smoothOp H (v + w).property.1)),
      MemLp.coeFn_toLp (bulkLp (smoothOp H v.property.1)),
      MemLp.coeFn_toLp (bulkLp (smoothOp H w.property.1)),
      Lp.coeFn_add ((bulkLp (smoothOp H v.property.1)).toLp _)
        ((bulkLp (smoothOp H w.property.1)).toLp _),
      ae_restrict_mem (domainOpen Ω).measurableSet] with x hvw hv hw hadd hx
    exact hvw.trans ((opAdd H v.property.1 w.property.1 (subset_closure hx)).trans
      (by simpa only [Pi.add_apply, hv, hw] using hadd.symm))
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (bulkLp (smoothOp H (c • v).property.1)),
      MemLp.coeFn_toLp (bulkLp (smoothOp H v.property.1)),
      Lp.coeFn_smul c ((bulkLp (smoothOp H v.property.1)).toLp _)] with x hcv hv hsmul
    exact hcv.trans ((congrFun (opSmul H c v) x).trans
      (by simpa only [Pi.smul_apply, RingHom.id_apply, hv] using hsmul.symm))

private def load (Ω : Domain d) [IsFiniteMeasure (surface Ω)]
    (H : Tensor d m) (g : Field d m) (hg : MemLp g ⊤ (surface Ω)) : tests Ω m →ₗ[ℝ] ℝ where
  toFun v := -(∫ x, inner ℝ (g x) (traceFlux Ω H v x) ∂surface Ω)
  map_add' v w := by
    have hi (z : tests Ω m) : Integrable (fun x => inner ℝ (g x) (traceFlux Ω H z x)) (surface Ω) :=
      innerIntegrable (hg.mono_exponent le_top) ((surfaceLp (smoothTraceFlux H z.property.1)).mono_exponent le_top)
    have he : (∫ x, inner ℝ (g x) (traceFlux Ω H (v + w) x) ∂surface Ω) =
        ∫ x, (inner ℝ (g x) (traceFlux Ω H v x) + inner ℝ (g x) (traceFlux Ω H w x)) ∂surface Ω := by
      apply integral_congr_ae
      have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
      filter_upwards [hae] with x hx
      have hd (z : tests Ω m) : DifferentiableAt ℝ (z : Field d m) x := by
        obtain ⟨U, hU, hKU, hz⟩ := z.property.1
        exact (hz.contDiffAt (hU.mem_nhds (hKU (frontier_subset_closure hx)))).differentiableAt (by simp)
      simp only [traceFlux, conormal]
      change inner ℝ (g x) (∑ i, Ω.normal x i • flux (fun _ => H) ((v : Field d m) + w) i x) = _
      simp only [fluxAdd H (hd v) (hd w), smul_add, Finset.sum_add_distrib, inner_add_right]
    change -(∫ x, inner ℝ (g x) (traceFlux Ω H (v + w) x) ∂surface Ω) = _
    rw [he, integral_add (hi v) (hi w)]
    ring
  map_smul' c v := by
    have he (x : Point d) : traceFlux Ω H (c • (v : Field d m)) x =
        c • traceFlux Ω H v x := by
      simp only [traceFlux, conormal, fluxSmul, Finset.smul_sum, smul_comm (Ω.normal x _) c]
    change -(∫ x, inner ℝ (g x) (traceFlux Ω H (c • (v : Field d m)) x) ∂surface Ω) =
      c * -(∫ x, inner ℝ (g x) (traceFlux Ω H v x) ∂surface Ω)
    simp only [he, real_inner_smul_right, integral_const_mul, mul_neg]

private theorem adjointSolve (hsolve : BoundedSmoothSolve.Stmt)
    (Ω : Domain d) (H : Tensor d m) (ell : ℝ) (hd : 2 ≤ d)
    (he : Elliptic ell (fun _ => H)) :
    ∀ F : Field d m, SmoothNear (closure Ω.interior) F →
      ∃ v : tests Ω m, EqOn (ellipticOp (adjoint (fun _ => H)) v) F Ω.interior := by
  let Hs : Tensor d m := fun i j => (H j i).transpose
  obtain ⟨M, hM⟩ := (Set.finite_range
    (fun p : Fin d × Fin d × Fin m × Fin m => ‖Hs p.1 p.2.1 p.2.2.1 p.2.2.2‖)).bddAbove
  have hbound : ScaledCoeffBound 0 1 Ω.interior (max 0 M) (fun _ => Hs) := by
    intro i j α β k hk x _
    have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp only [pow_zero, norm_iteratedFDeriv_zero, one_mul]
    exact (hM (Set.mem_range_self (i, j, α, β))).trans (le_max_right _ _)
  have hes : Elliptic ell (fun _ => Hs) :=
    (CellAdjointCoefficients.proof d m ell (fun _ => H)).1 he
  obtain ⟨_, _, solve⟩ := hsolve (m := m) Ω ell (max 0 M) hd he.1 (le_max_left _ _)
  intro F hF
  obtain ⟨v, hv, heq, hz, _⟩ := solve (fun _ => Hs) .dirichlet F 0 hes
    (smoothCoeff (constSmooth Hs)) hbound hF
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ (by intro h; cases h)
  exact ⟨⟨v, hv, hz⟩, heq⟩

private theorem denseForce (Ω : Domain d) (H : Tensor d m)
    (solve : ∀ F : Field d m, SmoothNear (closure Ω.interior) F →
      ∃ v : tests Ω m, EqOn (ellipticOp (fun _ => H) v) F Ω.interior) :
    DenseRange (force Ω H) := by
  intro u
  obtain ⟨F, hF, hlim⟩ := CompactTestDensity.proof Ω.interior (domainOpen Ω) Ω.nonempty Ω.bounded
    false (u : Field d m) (Lp.memLp u) (by simp)
  choose v hv using fun n => solve (F n)
    ⟨univ, isOpen_univ, subset_univ _, (hF n).1.1.contDiffOn⟩
  apply mem_closure_of_tendsto (f := fun n => force Ω H (v n)) (b := atTop)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    convert hlim using 1
    funext n
    let hf : MemLp (F n) 2 (bulk Ω) := (hF n).2.1
    have he : force Ω H (v n) = hf.toLp (F n) :=
      MemLp.toLp_congr (bulkLp (smoothOp H (v n).property.1)) hf
        ((ae_restrict_mem (domainOpen Ω).measurableSet).mono (hv n))
    change ‖force Ω H (v n) - u‖ = normLp 2 (bulk Ω) (F n - (u : Field d m))
    calc
      _ = ‖hf.toLp (F n) - (Lp.memLp u).toLp u‖ := by rw [he, Lp.toLp_coeFn]
      _ = _ := by
        rw [← hf.toLp_sub (Lp.memLp u), Lp.norm_toLp]
        simp [normLp, exponent, ← toReal_eLpNorm]
  · exact .of_forall fun n => mem_range_self (v n)

private theorem normIntegralBound [IsFiniteMeasure (bulk Ω)] {f : Field d m}
    (hf : MemLp f 2 (bulk Ω)) :
    (∫ x, ‖f x‖ ∂bulk Ω) ≤ Real.sqrt ((bulk Ω).real univ) * lpNorm f 2 (bulk Ω) := by
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hone : MemLp (fun _ : Point d => (1 : ℝ)) 2 (bulk Ω) := memLp_const _
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := bulk Ω) (f := fun _ => (1 : ℝ))
    (g := fun x => ‖f x‖) hc (by simpa using hone) (by simpa using hf.norm)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp) hf.aestronglyMeasurable]
  simpa [Real.sqrt_eq_rpow, measureReal_def] using h

private theorem continuousNormIntegral (Ω : Domain d) [IsFiniteMeasure (bulk Ω)] :
    Continuous (fun f : Lp (Value m) 2 (bulk Ω) => ∫ x, ‖f x‖ ∂bulk Ω) := by
  have he (f g : Lp (Value m) 2 (bulk Ω)) : (∫ x, ‖f x‖ ∂bulk Ω) - (∫ x, ‖g x‖ ∂bulk Ω) ≤
      Real.sqrt ((bulk Ω).real univ) * ‖f - g‖ := by
    rw [← integral_sub ((Lp.memLp f).integrable (by norm_num)).norm
      ((Lp.memLp g).integrable (by norm_num)).norm]
    refine le_trans (integral_mono_ae
      (((Lp.memLp f).integrable (by norm_num)).norm.sub ((Lp.memLp g).integrable (by norm_num)).norm)
      ((Lp.memLp (f - g)).integrable (by norm_num)).norm ?_) ?_
    · filter_upwards [Lp.coeFn_sub f g] with x hx
      exact hx ▸ norm_sub_norm_le _ _
    · exact (normIntegralBound (Lp.memLp (f - g))).trans_eq (by rw [← toReal_eLpNorm, Lp.norm_def])
  apply (LipschitzWith.of_dist_le_mul (K := ⟨_, Real.sqrt_nonneg ((bulk Ω).real univ)⟩) ?_).continuous
  intro f g
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  change -(Real.sqrt ((bulk Ω).real univ) * ‖f - g‖) ≤ _ ∧ _ ≤ _
  have hh := he g f
  rw [norm_sub_rev g f] at hh
  exact ⟨by linarith only [hh], he f g⟩

private theorem lpPair (u : Lp (Value m) 2 (bulk Ω)) {f : Field d m}
    (hf : MemLp f 2 (bulk Ω)) :
    inner ℝ u (hf.toLp f) = ∫ x, inner ℝ (u x) (f x) ∂bulk Ω := by
  rw [L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])

private theorem endpoint [IsFiniteMeasure (bulk Ω)] (u : Lp (Value m) 2 (bulk Ω))
    (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ z : Lp (Value m) 2 (bulk Ω), |inner ℝ u z| ≤ B * ∫ x, ‖z x‖ ∂bulk Ω) :
    ∀ᵐ x ∂bulk Ω, ‖u x‖ ≤ B := by
  let S := {x : Point d | B < ‖u x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable.norm
  let f := S.indicator (u : Field d m)
  have hf := (Lp.memLp u).indicator hS
  have h := (le_abs_self _).trans (hu (hf.toLp f))
  rw [lpPair u hf] at h
  have hnorm : (∫ x, ‖hf.toLp f x‖ ∂bulk Ω) = ∫ x, ‖f x‖ ∂bulk Ω :=
    integral_congr_ae (hf.coeFn_toLp.mono fun x hx => congrArg norm hx)
  rw [hnorm, ← integral_const_mul] at h
  have hi := innerIntegrable (Lp.memLp u) hf
  have hin := (hf.integrable (by norm_num)).norm.const_mul B
  have hpos (x : Point d) : 0 ≤ inner ℝ (u x) (f x) - B * ‖f x‖ := by
    by_cases hx : x ∈ S
    · change B < ‖u x‖ at hx
      simp only [f, Set.indicator_of_mem (show x ∈ S from hx), real_inner_self_eq_norm_sq]
      simpa [pow_two, mul_sub, mul_comm] using mul_nonneg (norm_nonneg (u x)) (sub_nonneg.mpr hx.le)
    · simp [f, Set.indicator_of_notMem hx]
  have hzero : (∫ x, (inner ℝ (u x) (f x) - B * ‖f x‖) ∂bulk Ω) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hpos)
    rw [integral_sub hi hin]
    exact sub_nonpos.mpr h
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall hpos) (hi.sub hin)).1 hzero]
    with x hx
  by_contra! hx'
  simp only [f, Set.indicator_of_mem (show x ∈ S from hx'), real_inner_self_eq_norm_sq] at hx
  have hmul := mul_pos (hB.trans_lt hx') (sub_pos.mpr hx')
  change ‖u x‖ ^ 2 - B * ‖u x‖ = 0 at hx
  linarith only [show ‖u x‖ * (‖u x‖ - B) = 0 by linear_combination hx, hmul]

private theorem normTopLe {u : Field d m} (hu : MemLp u ⊤ (bulk Ω)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂bulk Ω, ‖u x‖ ≤ B) : lpNorm u ⊤ (bulk Ω) ≤ B := by
  by_cases hμ : bulk Ω = 0
  · simpa [hμ] using hB
  · let : NeBot (ae (bulk Ω)) := ae_neBot.2 hμ
    rw [lpNorm_exponent_top_eq_essSup hu]
    exact essSup_le_of_ae_le _ h (isCoboundedUnder_le_of_le _ (fun _ => norm_nonneg _))

end RateBoundedDirichlet

/-- Bounded-data transposition, using the classical supremum estimate for the
smooth normalized conormal tests. AKMP L217–225 and SLN L8384–8394. -/
public theorem RateBoundedDirichlet.of_inputs (hclass : RateClassicalDirichlet.Stmt)
    (hsolve : BoundedSmoothSolve.Stmt) (hlip : LipDirichletBoundary.Stmt) :
    RateBoundedDirichlet.Stmt := by
  classical
  intro d m Ω H ell hd he
  let Hs : Tensor d m := fun i j => (H j i).transpose
  let : IsFiniteMeasure (surface Ω) := RateBoundedDirichlet.finiteSurface Ω hd
  let : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne
  obtain ⟨C, hC, htrace⟩ := RateBoundedDirichlet.traceBound hclass hlip Ω H ell hd he
  have hD := RateBoundedDirichlet.denseForce Ω Hs
    (RateBoundedDirichlet.adjointSolve hsolve Ω H ell hd he)
  refine ⟨C, hC, ?_⟩
  intro g hg
  let B := C * lpNorm g ⊤ (surface Ω)
  have hB : 0 ≤ B := mul_nonneg hC.le lpNorm_nonneg
  let T := RateBoundedDirichlet.load Ω Hs g hg
  let e := RateBoundedDirichlet.force Ω Hs
  have hload (v : RateBoundedDirichlet.tests Ω m) :
      ‖T v‖ ≤ B * ∫ x, ‖e v x‖ ∂bulk Ω := by
    let b := RateBoundedDirichlet.traceFlux Ω Hs v
    have hb := RateBoundedDirichlet.surfaceLp (RateBoundedDirichlet.smoothTraceFlux Hs v.property.1)
    have hbi := (hb.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable (by norm_num)
    have hh : (∫ x, ‖e v x‖ ∂bulk Ω) =
        ∫ x, ‖ellipticOp (fun _ => Hs) v x‖ ∂bulk Ω :=
      integral_congr_ae ((MemLp.coeFn_toLp
        (RateBoundedDirichlet.bulkLp (RateBoundedDirichlet.smoothOp Hs v.property.1))).mono
          fun x hx => congrArg norm hx)
    change ‖-(∫ x, inner ℝ (g x) (b x) ∂surface Ω)‖ ≤ _
    rw [norm_neg, hh]
    calc
      _ ≤ ∫ x, ‖inner ℝ (g x) (b x)‖ ∂surface Ω := norm_integral_le_integral_norm _
      _ ≤ ∫ x, lpNorm g ⊤ (surface Ω) * ‖b x‖ ∂surface Ω := by
        apply integral_mono_ae (RateBoundedDirichlet.innerIntegrable
          (hg.mono_exponent le_top) (hb.mono_exponent le_top)).norm (hbi.norm.const_mul _)
        filter_upwards [ae_le_lpNorm_exponent_top hg] with x hx
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      _ ≤ _ := by
        rw [integral_const_mul]
        unfold B
        rw [mul_comm C, mul_assoc]
        exact mul_le_mul_of_nonneg_left (htrace v v.property.1 v.property.2) lpNorm_nonneg
  have hbound : ∃ K, ∀ v, ‖T v‖ ≤ K * ‖e v‖ := by
    refine ⟨B * Real.sqrt ((bulk Ω).real univ), fun v => (hload v).trans ?_⟩
    calc
      _ ≤ B * (Real.sqrt ((bulk Ω).real univ) * lpNorm (e v) 2 (bulk Ω)) :=
        mul_le_mul_of_nonneg_left (RateBoundedDirichlet.normIntegralBound (Lp.memLp (e v))) hB
      _ = _ := by simp only [Lp.norm_def, toReal_eLpNorm, ← mul_assoc]
  let L := T.extendOfNorm e
  let u := (InnerProductSpace.toDual ℝ (Lp (Value m) 2 (bulk Ω))).symm L
  have hR (z : Lp (Value m) 2 (bulk Ω)) : inner ℝ u z = L z :=
    InnerProductSpace.toDual_symm_apply
  have hL : ∀ z : Lp (Value m) 2 (bulk Ω), |L z| ≤ B * ∫ x, ‖z x‖ ∂bulk Ω := by
    intro z
    refine hD.induction_on z ?_ ?_
    · exact isClosed_le (L.continuous.abs)
        ((RateBoundedDirichlet.continuousNormIntegral Ω).const_mul B)
    · intro v
      rw [show L (e v) = T v from LinearMap.extendOfNorm_eq hD hbound v]
      exact hload v
  have huae := RateBoundedDirichlet.endpoint u B hB (fun z => by rw [hR]; exact hL z)
  have hu := memLp_top_of_bound (Lp.aestronglyMeasurable u) B huae
  have hnorm := RateBoundedDirichlet.normTopLe hu hB huae
  have hsol : BoundedDirichlet Ω H g (u : Field d m) := by
    refine ⟨hg, hu, fun φ hφ hz => ⟨?_, ?_, ?_⟩⟩
    · exact RateBoundedDirichlet.innerIntegrable (Lp.memLp u)
        (RateBoundedDirichlet.bulkLp (RateBoundedDirichlet.smoothOp Hs hφ))
    · exact RateBoundedDirichlet.innerIntegrable (hg.mono_exponent le_top)
        ((RateBoundedDirichlet.surfaceLp (RateBoundedDirichlet.smoothTraceFlux Hs hφ)).mono_exponent le_top)
    · let v : RateBoundedDirichlet.tests Ω m := ⟨φ, hφ, hz⟩
      change (∫ x, inner ℝ (u x) (ellipticOp (fun _ => Hs) v x) ∂bulk Ω) = T v
      rw [← RateBoundedDirichlet.lpPair u (RateBoundedDirichlet.bulkLp (RateBoundedDirichlet.smoothOp Hs hφ))]
      exact (hR (e v)).trans (LinearMap.extendOfNorm_eq hD hbound v)
  have huniq (v : Field d m) (hv : BoundedDirichlet Ω H g v) : v =ᵐ[bulk Ω] u := by
    have hv2 := hv.2.1.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
    let w := hv2.toLp v
    have hpair (f : Lp (Value m) 2 (bulk Ω)) : inner ℝ w f = inner ℝ u f := by
      refine hD.induction_on f ?_ ?_
      · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      · intro φ
        let hφ := RateBoundedDirichlet.bulkLp (RateBoundedDirichlet.smoothOp Hs φ.property.1)
        change inner ℝ w (hφ.toLp _) = inner ℝ u (hφ.toLp _)
        rw [RateBoundedDirichlet.lpPair w hφ, RateBoundedDirichlet.lpPair u hφ]
        have heq := hv.2.2 φ φ.property.1 φ.property.2
        have heq' := hsol.2.2 φ φ.property.1 φ.property.2
        exact (integral_congr_ae (hv2.coeFn_toLp.mono fun x hx => congrArg (fun z => inner ℝ z (ellipticOp (fun _ => Hs) φ x)) hx)).trans
          (heq.2.2.trans heq'.2.2.symm)
    have heq : w = u := by
      have hz : inner ℝ (w - u) (w - u) = 0 := by
        rw [inner_sub_left, hpair (w - u), sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
    exact heq ▸ hv2.coeFn_toLp.symm
  refine ⟨⟨u, hsol, huniq⟩, fun v hv => ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae (huniq v hv), toReal_eLpNorm]
  exact hnorm

end BoundaryLayers
