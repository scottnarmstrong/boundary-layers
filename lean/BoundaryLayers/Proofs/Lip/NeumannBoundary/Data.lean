/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Statements.Lip.Bridge
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.StripVolume
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The fixed-domain Neumann estimate of PROOF §3.3. The boundary datum and
tangential integration by parts are from SZ16 L110–126 and L549–582.
The volume-mean normalization is as in SZ16 L3471–3480. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

namespace LipNeumannData

variable {d m : ℕ} {Ω : Domain d}

private theorem faceAE : ∀ᵐ y ∂surface Ω, y ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem nearMono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set (Point d)} {f : Point d → E} (h : SmoothNear T f) (hST : S ⊆ T) :
    SmoothNear S f := by
  obtain ⟨U, hU, hTU, hf⟩ := h
  exact ⟨U, hU, hST.trans hTU, hf⟩
private theorem nearDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (h : SmoothNear S f) {y : Point d} (hy : y ∈ S) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨U, hU, hSU, hf⟩ := h
  exact hf.contDiffAt (hU.mem_nhds (hSU hy))
private theorem nearSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (h : SmoothNear S f) (c : E) :
    SmoothNear S (fun y => f y - c) := by
  obtain ⟨U, hU, hSU, hf⟩ := h
  exact ⟨U, hU, hSU, hf.sub contDiffOn_const⟩

private theorem constNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} (c : E) : SmoothNear S (fun _ => c) :=
  ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

private def slice (i j : Fin d) : Vec (NeumannIndex d m) →L[ℝ] Value m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (i, j, α))

private def tangentArray (Ω : Domain d) (v : Field d m) (x : Point d) :
    Vec (NeumannIndex d m) :=
  vec fun (i, j, α) => (fderiv ℝ v x (tangent (Ω.normal x) i j)) α

private theorem tangentialPair (ht : TangentialGreen.Stmt) (hd : 2 ≤ d)
    {g : Point d → Vec (NeumannIndex d m)} {v : Field d m}
    (hg : SmoothNear (boundary Ω) g) (hv : SmoothNear (boundary Ω) v) :
    let f := fun x => inner ℝ (TangentialDatum Ω g x) (v x)
    let k := fun x => inner ℝ (g x) (tangentArray Ω v x)
    Integrable f (surface Ω) ∧ Integrable k (surface Ω) ∧
    (∫ x, f x ∂surface Ω) = -(∫ x, k x ∂surface Ω) := by
  classical
  let T (a : Fin d × Fin d) x := tangent (Ω.normal x) a.1 a.2
  let L (a : Fin d × Fin d) : Vec (NeumannIndex d m) →L[ℝ] Value m := slice a.1 a.2
  let f (a : Fin d × Fin d) x := inner ℝ (L a (fderiv ℝ g x (T a x))) (v x)
  let k (a : Fin d × Fin d) x := inner ℝ (L a (g x)) (fderiv ℝ v x (T a x))
  have h (a : Fin d × Fin d) : Integrable (f a) (surface Ω) ∧
      Integrable (k a) (surface Ω) ∧
      (∫ x, f a x ∂surface Ω) = -(∫ x, k a x ∂surface Ω) := by
    obtain ⟨U, hU, hsub, hUg⟩ := hg
    obtain ⟨hf, hk, he⟩ := ht Ω hd a.1 a.2 (L a ∘ g) v
      ⟨U, hU, hsub, (L a).contDiff.comp_contDiffOn hUg⟩ hv
    have hder : (fun x => inner ℝ (fderiv ℝ (L a ∘ g) x (T a x)) (v x)) =ᵐ[surface Ω] f a :=
      faceAE.mono fun x hx => by
        change inner ℝ (fderiv ℝ (L a ∘ g) x (T a x)) (v x) = _
        rw [((L a).hasFDerivAt.comp x ((hUg.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt
          (by simp)).hasFDerivAt).fderiv]
        rfl
    exact ⟨hf.congr hder, hk, (integral_congr_ae hder).symm.trans he⟩
  have hf (x : Point d) : inner ℝ (TangentialDatum Ω g x) (v x) = ∑ a, f a x := by
    have he : TangentialDatum Ω g x = ∑ a, L a (fderiv ℝ g x (T a x)) := by
      ext α
      change _ = EuclideanSpace.proj α (∑ a, L a (fderiv ℝ g x (T a x)))
      rw [map_sum, Fintype.sum_prod_type]
      rfl
    rw [he, sum_inner]
  have hk (x : Point d) : inner ℝ (g x) (tangentArray Ω v x) = ∑ a, k a x := by
    simp only [k, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
    rfl
  simp only [hf, hk]
  refine ⟨integrable_finsetSum _ (fun a _ => (h a).1),
    integrable_finsetSum _ (fun a _ => (h a).2.1), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (h a).1),
    integral_finsetSum _ (fun a _ => (h a).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => (h a).2.2

private theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hΩ, _⟩ := Ω.definingFunction
  rw [hΩ]
  exact isOpen_lt hρ.continuous continuous_const

private theorem reference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

private theorem openDisjoint : Disjoint Ω.interior (boundary Ω) := by
  rw [boundary, frontier, (domainOpen Ω).interior_eq]
  exact disjoint_sdiff_right
private theorem adjointPair (A : Coeff d m) (W V : FluxField d m) (x : Point d) :
    gradientPair (adjoint A) V W x = gradientPair A W V x := by
  classical
  simp only [gradientPair, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, actOnGradient,
    adjoint, Matrix.transpose_apply]
  change (∑ a : Fin d × Fin m, W x a * (∑ j, ∑ β, A x j a.1 β a.2 * V x (j, β))) =
    ∑ b : Fin d × Fin m, V x b * (∑ i, ∑ α, A x b.1 i b.2 α * W x (i, α))
  simp only [Finset.mul_sum]
  calc
    _ = ∑ a : Fin d × Fin m, ∑ b : Fin d × Fin m,
        W x a * (A x b.1 a.1 b.2 a.2 * V x b) :=
      Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type
        (fun b : Fin d × Fin m => W x a * (A x b.1 a.1 b.2 a.2 * V x b))).symm
    _ = ∑ b : Fin d × Fin m, ∑ a : Fin d × Fin m,
        V x b * (A x b.1 a.1 b.2 a.2 * W x a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ = _ := Finset.sum_congr rfl fun b _ => Fintype.sum_prod_type _

private theorem finiteFace (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨r, hr, hcover⟩ := (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt
    0 (0 : Point d)
  obtain ⟨C, _, hball⟩ := DomainSurfaceBall.proof Ω hd
  have ha : (univ : Set (Point d)) ≤ᵐ[surface Ω] ball 0 r :=
    faceAE.mono fun x hx _ => hcover hx
  exact ⟨(measure_mono_ae ha).trans_lt
    ((hball _ _ (reference Ω) 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

private theorem faceLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Point d → E} (hq : ContinuousOn q (boundary Ω)) : MemLp q ⊤ (surface Ω) := by
  have hK := Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := hK.bddAbove_image hq.norm
  have hm : AEStronglyMeasurable q (surface Ω) :=
    hq.aestronglyMeasurable isClosed_frontier.measurableSet
  exact memLp_top_of_bound hm M (faceAE.mono fun x hx => hM (mem_image_of_mem _ hx))

private theorem nearContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {q : Point d → E} (hq : SmoothNear S q) : ContinuousOn q S := by
  obtain ⟨U, _, hU, hqU⟩ := hq
  exact hqU.continuousOn.mono hU

private theorem compatibility (ht : TangentialGreen.Stmt) (hd : 2 ≤ d)
    {A : Coeff d m} {g : Point d → Vec (NeumannIndex d m)} {q u : Field d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hg : SmoothNear (boundary Ω) g) (hq : SmoothNear (boundary Ω) q)
    (hu : ClassicalNeumann Ω A 0 (TangentialDatum Ω g + q) u) :
    (∫ y, q y ∂surface Ω) = 0 := by
  ext α
  let e : Value m := EuclideanSpace.single α 1
  let P : Value m →L[ℝ] ℝ := EuclideanSpace.proj α
  have hp (v : Value m) : inner ℝ v e = P v := by
    simp [P, e, PiLp.inner_apply, EuclideanSpace.single]
  let : IsFiniteMeasure (surface Ω) := finiteFace Ω hd
  have hqi : Integrable q (surface Ω) :=
    ((faceLp (nearContinuous hq)).mono_exponent (p := 1) le_top).integrable (by norm_num)
  have hqP := P.integrable_comp hqi
  obtain ⟨hti, _, he⟩ := tangentialPair ht hd hg (constNear e)
  have htzero : (∫ y, inner ℝ (TangentialDatum Ω g y) e ∂surface Ω) = 0 := by
    have ha (x : Point d) : tangentArray Ω (fun _ => e) x = 0 := by
      ext b
      change (fderiv ℝ (fun _ : Point d => e) x (tangent (Ω.normal x) b.1 b.2.1)) b.2.2 = _
      simp
    simpa only [ha, inner_zero_right, integral_zero, neg_zero] using he
  obtain ⟨_, _, _, hgreen⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    A u (fun _ => e) hA hu.1 (constNear e) (Or.inl Ω.bounded)
  have hz₁ : (fun y => gradientPair A (gradVec u) (gradVec fun _ => e) y) = fun _ => 0 := by
    funext y
    have he' : gradVec (fun _ : Point d => e) y = 0 := by
      ext b
      change (fderiv ℝ (fun _ : Point d => e) y (basis b.1)) b.2 = _
      simp
    simp [gradientPair, he']
  have hz₂ : (fun y => inner ℝ (ellipticOp A u y) e) =ᵐ[bulk Ω] fun _ => 0 :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono fun y hy => by
      change inner ℝ (ellipticOp A u y) e = 0
      rw [hu.2.1 hy]
      simp
  have hB : (fun y => inner ℝ (conormal A (Ω.normal y) u y) e) =ᵐ[surface Ω]
      fun y => inner ℝ (TangentialDatum Ω g y) e + P (q y) :=
    faceAE.mono fun y hy => by
      change inner ℝ (conormal A (Ω.normal y) u y) e =
        inner ℝ (TangentialDatum Ω g y) e + P (q y)
      rw [hu.2.2.1 y hy, Pi.add_apply, inner_add_left, ← hp (q y)]
  change (∫ y, gradientPair A (gradVec u) (gradVec fun _ => e) y ∂bulk Ω) =
    (∫ y, inner ℝ (ellipticOp A u y) e ∂bulk Ω) +
    (∫ y, inner ℝ (conormal A (Ω.normal y) u y) e ∂surface Ω) at hgreen
  rw [hz₁, integral_zero, integral_congr_ae hz₂, integral_zero, zero_add,
    integral_congr_ae hB, integral_add hti hqP, htzero, zero_add] at hgreen
  change P (∫ y, q y ∂surface Ω) = 0
  rw [← P.integral_comp_comm hqi]
  exact hgreen.symm

private theorem bulkContinuousIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContinuousOn f (closure Ω.interior)) : Integrable f (bulk Ω) :=
  (hf.integrableOn_compact Ω.bounded.isCompact_closure).mono_set subset_closure

private theorem fluxTest (hd : 2 ≤ d) {u : Field d m} {G : FluxField d m}
    (hu : SmoothNear (closure Ω.interior) u) (hG : ContDiff ℝ ∞ G)
    (hGΩ : tsupport G ⊆ Ω.interior) :
    (∫ x, inner ℝ (G x) (gradVec u x) ∂bulk Ω) =
      ∫ x, inner ℝ (u x) (-(fluxDiv G x)) ∂bulk Ω := by
  let P : FluxField d 1 := fun x => vec fun i => inner ℝ (fluxRow G i.1 x) (u x)
  let π : Value 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hrow (i : Fin d) : ContDiff ℝ ∞ (fluxRow G i) :=
    contDiff_euclidean.2 fun α => contDiff_euclidean.1 hG (i, α)
  obtain ⟨U, hU, hΩ, huU⟩ := hu
  have hP : SmoothNear (closure Ω.interior) P := by
    refine ⟨U, hU, hΩ, contDiffOn_euclidean.2 ?_⟩
    rintro ⟨i, a⟩
    exact (hrow i).contDiffOn.inner ℝ huU
  let f := fun x => inner ℝ (fluxDiv G x) (u x)
  let g := fun x => inner ℝ (G x) (gradVec u x)
  have hdP (x : Point d) (hx : x ∈ Ω.interior) : π (fluxDiv P x) = f x + g x := by
    have hder (i : Fin d) : π (derivCoord i (fluxRow P i) x) =
        inner ℝ (derivCoord i (fluxRow G i) x) (u x) +
          inner ℝ (fluxRow G i x) (derivCoord i u x) := by
      have hgi := (hrow i).differentiable (by simp) x
      have hui := (huU.contDiffAt (hU.mem_nhds (hΩ (subset_closure hx)))).differentiableAt
        (by simp)
      have hident : (π ∘ fluxRow P i) = fun y => inner ℝ (fluxRow G i y) (u y) := rfl
      have hp : DifferentiableAt ℝ (fluxRow P i) x :=
        ((contDiffOn_euclidean.2 fun _ =>
          (hrow i).contDiffOn.inner ℝ huU : ContDiffOn ℝ ∞ (fluxRow P i) U).contDiffAt
            (hU.mem_nhds (hΩ (subset_closure hx)))).differentiableAt (by simp)
      have hh := (π.hasFDerivAt.comp x hp.hasFDerivAt).fderiv
      rw [hident] at hh
      rw [derivCoord, ← ContinuousLinearMap.comp_apply, ← hh]
      simpa only [derivCoord, add_comm] using fderiv_inner_apply ℝ hgi hui (basis i)
    have hsum : (∑ i, inner ℝ (fluxRow G i x) (derivCoord i u x)) =
        inner ℝ (G x) (gradVec u x) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      rfl
    simp only [f, g, fluxDiv, map_sum, hder, Finset.sum_add_distrib, sum_inner, hsum]
  have hfi : Integrable f (bulk Ω) := by
    apply bulkContinuousIntegrable
    have hs : ContDiff ℝ ∞ (fluxDiv G) :=
      ContDiff.sum fun i _ => ((hrow i).fderiv_right (by simp)).clm_apply contDiff_const
    exact hs.continuous.continuousOn.inner (𝕜 := ℝ) (huU.continuousOn.mono hΩ)
  have hgi : Integrable g (bulk Ω) := by
    apply bulkContinuousIntegrable
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := huU.fderiv_of_isOpen hU (by simp)
    have hgrad : ContDiffOn ℝ ∞ (gradVec u) U := contDiffOn_euclidean.2 fun i => by
      change ContDiffOn ℝ ∞ (fun x => (fderiv ℝ u x (basis i.1)) i.2) U
      exact (EuclideanSpace.proj (𝕜 := ℝ) i.2).contDiff.comp_contDiffOn
        (hfd.clm_apply (contDiffOn_const (c := basis i.1)))
    exact hG.continuous.continuousOn.inner (𝕜 := ℝ) (hgrad.continuousOn.mono hΩ)
  obtain ⟨hi, hn, he⟩ := DomainDivergence.proof Ω Ω.interior Ω.normal hd (reference Ω) P hP
    (Or.inl Ω.bounded)
  have hzero : normalFlux Ω.normal P =ᵐ[surface Ω] (fun _ => 0) := faceAE.mono fun x hx => by
    have hxG : G x = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      Set.disjoint_left.mp openDisjoint (hGΩ h) hx)
    change normalFlux Ω.normal P x = 0
    have hz (i : Fin d) : fluxRow P i x = 0 := by
      ext a
      change inner ℝ (fluxRow G i x) (u x) = _
      have hrowzero : fluxRow G i x = 0 := by ext b; exact congrArg (fun v => v (i,b)) hxG
      simp [hrowzero]
    simp [normalFlux, hz]
  change (∫ x, fluxDiv P x ∂bulk Ω) = ∫ x, normalFlux Ω.normal P x ∂surface Ω at he
  rw [integral_congr_ae hzero, integral_zero] at he
  have he' := congrArg π he
  change Integrable (fluxDiv P) (bulk Ω) at hi
  rw [← π.integral_comp_comm hi, map_zero] at he'
  have hae : (fun x => π (fluxDiv P x)) =ᵐ[bulk Ω] fun x => f x + g x :=
    (ae_restrict_mem (domainOpen Ω).measurableSet).mono (fun x hx => hdP x hx)
  rw [integral_congr_ae hae, integral_add hfi hgi] at he'
  change (∫ x, g x ∂bulk Ω) = _
  calc
    _ = -(∫ x, f x ∂bulk Ω) := by linarith
    _ = _ := by simp only [f, inner_neg_right, integral_neg, real_inner_comm]

private theorem shiftedPair (ht : TangentialGreen.Stmt) (hd : 2 ≤ d)
    {A : Coeff d m} {g : Point d → Vec (NeumannIndex d m)} {q u ψ : Field d m}
    {G : FluxField d m} (hA : SmoothCoeffNear (closure Ω.interior) A)
    (hg : SmoothNear (boundary Ω) g) (hq : SmoothNear (boundary Ω) q)
    (hu : ClassicalNeumann Ω A 0 (TangentialDatum Ω g + q) u)
    (hψ : ClassicalNeumann Ω (adjoint A) (-(fluxDiv G)) 0 ψ)
    (hG : ContDiff ℝ ∞ G) (hGΩ : tsupport G ⊆ Ω.interior)
    (hmean : (∫ y, q y ∂surface Ω) = 0) (c : Vec (NeumannIndex d m)) (cψ : Value m) :
    let J := fun y => inner ℝ (g y - c) (tangentArray Ω ψ y)
    let K := fun y => inner ℝ (q y) (ψ y - cψ)
    Integrable J (surface Ω) ∧ Integrable K (surface Ω) ∧
      (∫ x, inner ℝ (G x) (gradVec u x) ∂bulk Ω) =
        -(∫ y, J y ∂surface Ω) + ∫ y, K y ∂surface Ω := by
  let : IsFiniteMeasure (surface Ω) := finiteFace Ω hd
  have hψface : SmoothNear (boundary Ω) ψ := nearMono hψ.1 frontier_subset_closure
  obtain ⟨hti, hJ, htang⟩ := tangentialPair ht hd (nearSub hg c) hψface
  have hqint : Integrable q (surface Ω) :=
    ((faceLp (nearContinuous hq)).mono_exponent (p := 1) le_top).integrable (by norm_num)
  have hqψ : Integrable (fun y => inner ℝ (q y) (ψ y)) (surface Ω) :=
    ((faceLp ((nearContinuous hq).inner (𝕜 := ℝ) (nearContinuous hψface))).mono_exponent
      (p := 1) le_top).integrable (by norm_num)
  have hcint := hqint.inner_const (𝕜 := ℝ) cψ
  have hc0 : (∫ y, inner ℝ (q y) cψ ∂surface Ω) = 0 := by
    calc
      _ = ∫ y, inner ℝ cψ (q y) ∂surface Ω :=
        integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)
      _ = _ := by rw [integral_inner hqint, hmean, inner_zero_right]
  have hK := hqψ.sub hcint
  refine ⟨hJ, by
    simp only [inner_sub_right]
    exact hK, ?_⟩
  obtain ⟨_, _, _, hp⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    A u ψ hA hu.1 hψ.1 (Or.inl Ω.bounded)
  obtain ⟨_, _, _, ha⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    (adjoint A) ψ u (fun i j α β => hA j i β α) hψ.1 hu.1 (Or.inl Ω.bounded)
  have hV : ∀ᵐ y ∂bulk Ω, y ∈ Ω.interior := ae_restrict_mem (domainOpen Ω).measurableSet
  have hpV : (fun y => inner ℝ (ellipticOp A u y) (ψ y)) =ᵐ[bulk Ω] (fun _ => 0) :=
    hV.mono fun y hy => by
      change inner ℝ (ellipticOp A u y) (ψ y) = 0
      rw [hu.2.1 hy, Pi.zero_apply, inner_zero_left]
  have haV : (fun y => inner ℝ (ellipticOp (adjoint A) ψ y) (u y)) =ᵐ[bulk Ω]
      fun y => inner ℝ (u y) (-(fluxDiv G y)) := hV.mono fun y hy => by
    change inner ℝ (ellipticOp (adjoint A) ψ y) (u y) = _
    rw [hψ.2.1 hy, Pi.neg_apply, real_inner_comm]
  have haS : (fun y => inner ℝ (conormal (adjoint A) (Ω.normal y) ψ y) (u y)) =ᵐ[surface Ω] (fun _ => 0) :=
    faceAE.mono fun y hy => by
      change inner ℝ (conormal (adjoint A) (Ω.normal y) ψ y) (u y) = 0
      rw [hψ.2.2.1 y hy, Pi.zero_apply, inner_zero_left]
  have hpS : (fun y => inner ℝ (conormal A (Ω.normal y) u y) (ψ y)) =ᵐ[surface Ω]
      fun y => inner ℝ (TangentialDatum Ω (fun y => g y - c) y) (ψ y) +
        inner ℝ (q y) (ψ y) := faceAE.mono fun y hy => by
    change inner ℝ (conormal A (Ω.normal y) u y) (ψ y) =
      inner ℝ (TangentialDatum Ω (fun y => g y - c) y) (ψ y) + _
    rw [hu.2.2.1 y hy, Pi.add_apply, inner_add_left,
      show TangentialDatum Ω (fun y => g y - c) y = TangentialDatum Ω g y by
        unfold TangentialDatum
        rw [(((nearDiff hg hy).differentiableAt (by simp)).hasFDerivAt.sub_const c).fderiv]]
  change (∫ y, gradientPair A (gradVec u) (gradVec ψ) y ∂bulk Ω) =
    (∫ y, inner ℝ (ellipticOp A u y) (ψ y) ∂bulk Ω) +
    (∫ y, inner ℝ (conormal A (Ω.normal y) u y) (ψ y) ∂surface Ω) at hp
  change (∫ y, gradientPair (adjoint A) (gradVec ψ) (gradVec u) y ∂bulk Ω) =
    (∫ y, inner ℝ (ellipticOp (adjoint A) ψ y) (u y) ∂bulk Ω) +
    (∫ y, inner ℝ (conormal (adjoint A) (Ω.normal y) ψ y) (u y) ∂surface Ω) at ha
  rw [integral_congr_ae hpV, integral_zero, zero_add, integral_congr_ae hpS,
    integral_add hti hqψ, htang] at hp
  rw [integral_congr_ae haV, integral_congr_ae haS, integral_zero, add_zero] at ha
  simp only [adjointPair] at ha
  rw [fluxTest hd hu.1 hG hGΩ, ← ha, hp]
  change _ = _ + ∫ y, inner ℝ (q y) (ψ y - cψ) ∂surface Ω
  simp only [inner_sub_right, integral_sub hqψ hcint, hc0, sub_zero]

private theorem depth_eq (hd : 2 ≤ d) {x : Point d} (hx : x ∈ Ω.interior) :
    infDist x (boundary Ω) = infDist x Ω.interiorᶜ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hp : Ω.interior ≠ univ :=
    fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)
  obtain ⟨y, hy, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hp
  have hsub : boundary Ω ⊆ Ω.interiorᶜ := by
    rw [boundary, frontier, (domainOpen Ω).interior_eq]
    exact sdiff_subset_compl _ _
  exact le_antisymm ((infDist_le_dist_of_mem hy).trans_eq he.symm)
    (infDist_le_infDist_of_subset hsub ⟨y, hy⟩)
private theorem depth_pos (hd : 2 ≤ d) {x : Point d} (hx : x ∈ Ω.interior) :
    0 < infDist x (boundary Ω) := by
  rw [depth_eq hd hx]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (domainOpen Ω) x hx
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hn : Ω.interiorᶜ.Nonempty := nonempty_compl.2
    (fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded))
  exact hr.trans_le ((le_infDist hn).mpr fun y hy => le_of_not_gt fun h =>
    hy (hball (mem_ball.mpr (by simpa only [dist_comm] using h))))

private theorem vecNormBound {ι : Type*} [Fintype ι] (v : Vec ι) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖v i‖ ≤ M) : ‖v‖ ≤ Real.sqrt (Fintype.card ι) * M := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ => by
      have hi := h i
      rw [Real.norm_eq_abs] at hi
      exact (sq_le_sq).2 (by simpa [abs_of_nonneg hM] using hi)
    _ = _ := by simp

private theorem tangentBound (v : Field d m) {y : Point d} (hy : y ∈ boundary Ω) :
    ‖tangentArray Ω v y‖ ≤ (2 * Real.sqrt (Fintype.card (NeumannIndex d m))) * ‖gradVec v y‖ := by
  have hn : ‖Ω.normal y‖ = 1 := by
    obtain ⟨_, _, _, h⟩ := Ω.definingFunction
    exact (h y hy).2.1
  have hn' (i : Fin d) : ‖Ω.normal y i‖ ≤ 1 := hn ▸ PiLp.norm_apply_le (Ω.normal y) i
  refine (vecNormBound _ (M := 2 * ‖gradVec v y‖) (by positivity) ?_).trans_eq (by ring)
  rintro ⟨i, j, α⟩
  change ‖(fderiv ℝ v y (tangent (Ω.normal y) i j)) α‖ ≤ _
  rw [tangent, map_sub, map_smul, map_smul, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  exact (norm_sub_le _ _).trans (by
    simp only [norm_smul, ← show ‖gradVec v y (j, α)‖ =
      ‖(fderiv ℝ v y (basis j)) α‖ from rfl, ← show ‖gradVec v y (i, α)‖ =
      ‖(fderiv ℝ v y (basis i)) α‖ from rfl]
    have hi := mul_le_mul (hn' i) (PiLp.norm_apply_le (gradVec v y) (j, α))
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hj := mul_le_mul (hn' j) (PiLp.norm_apply_le (gradVec v y) (i, α))
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith)

private theorem kernelIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 2 ≤ d) {x : Point d} (hx : x ∈ Ω.interior) (s : ℝ)
    {f : Point d → E} (hf : SmoothNear (boundary Ω) f) :
    Integrable (fun y => dist x y ^ s * ‖f y‖) (surface Ω) := by
  let : IsFiniteMeasure (surface Ω) := finiteFace Ω hd
  have hcont : ContinuousOn (fun y => dist x y ^ s) (boundary Ω) :=
    (continuous_const.dist continuous_id).continuousOn.rpow_const fun y hy =>
      Or.inl (ne_of_gt ((depth_pos hd hx).trans_le (infDist_le_dist_of_mem hy)))
  exact ((faceLp (hcont.mul (nearContinuous hf).norm)).mono_exponent (p := 1)
    le_top).integrable (by norm_num)

private theorem gradContinuousAt {u : Field d m} {x : Point d}
    (hu : ContDiffAt ℝ ∞ u x) : ContinuousAt (gradVec u) x := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hu.fderiv_right (by simp)
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
  refine contDiffAt_euclidean.2 fun i => ?_
  change ContDiffAt ℝ ∞ (fun y => (fderiv ℝ u y (basis i.1)) i.2) x
  exact (EuclideanSpace.proj (𝕜 := ℝ) i.2).contDiff.contDiffAt.comp x
    (hfd.clm_apply contDiffAt_const)

private theorem smoothOsc {A : Coeff d m} (hA : SmoothCoefficients A) (ε : ℝ) :
    SmoothCoeffNear (closure Ω.interior) (oscillating A ε) := fun i j α β =>
  ⟨univ, isOpen_univ, subset_univ _, ((hA.2 i j α β).comp (contDiff_id.const_smul _)).contDiffOn⟩

private theorem gradientEstimate (ht : TangentialGreen.Stmt) (hs : LipSmoothDipole.Stmt)
    (hd : 2 ≤ d) {ell : ℝ} {A : Coeff d m} (hEll : Elliptic ell A)
    (hAs : SmoothCoefficients A) :
    ∃ D > 0, ∀ {ε : ℝ} {g : Point d → Vec (NeumannIndex d m)} {q u : Field d m},
      0 < ε → SmoothNear (boundary Ω) g → SmoothNear (boundary Ω) q →
      ClassicalNeumann Ω (oscillating A ε) 0 (TangentialDatum Ω g + q) u →
      (∫ y, q y ∂surface Ω) = 0 →
      ∀ x ∈ Ω.interior, ∀ c : Vec (NeumannIndex d m),
        ‖gradVec u x‖ ≤ D * ((∫ y, dist x y ^ (-(d : ℝ)) * ‖g y - c‖ ∂surface Ω) +
          ∫ y, dist x y ^ (1 - (d : ℝ)) * ‖q y‖ ∂surface Ω) := by
  let L : ℝ := 2 * Real.sqrt (Fintype.card (NeumannIndex d m))
  have hL : 0 ≤ L := by positivity
  obtain ⟨ρ, K, C, hρ, hK, hC, hsolve⟩ := hs Ω ell A hd hEll hAs
  refine ⟨(L + 1) * C, by positivity, ?_⟩
  intro ε g q u hε hg hq hu hmean x hx c
  let f := fun y => dist x y ^ (-(d : ℝ)) * ‖g y - c‖
  let h := fun y => dist x y ^ (1 - (d : ℝ)) * ‖q y‖
  have hf : Integrable f (surface Ω) := kernelIntegrable hd hx _ (nearSub hg c)
  have hh : Integrable h (surface Ω) := kernelIntegrable hd hx _ hq
  have hfn (y : Point d) : 0 ≤ f y := by dsimp [f]; positivity
  have hhn (y : Point d) : 0 ≤ h y := by dsimp [h]; positivity
  change ‖gradVec u x‖ ≤ (L + 1) * C * ((∫ y, f y ∂surface Ω) + ∫ y, h y ∂surface Ω)
  by_cases hz : gradVec u x = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg (integral_nonneg hfn) (integral_nonneg hhn))
  let e := ‖gradVec u x‖⁻¹ • gradVec u x
  have hn : 0 < ‖gradVec u x‖ := norm_pos_iff.mpr hz
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hei : inner ℝ e (gradVec u x) = ‖gradVec u x‖ := by
    dsimp only [e]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hn.ne', one_mul]
  apply le_of_forall_pos_le_add
  intro η hη
  let I : Point d → ℝ := fun y => inner ℝ e (gradVec u y)
  have hI : ContinuousAt I x :=
    continuousAt_const.inner (𝕜 := ℝ) (gradContinuousAt (nearDiff hu.1 (subset_closure hx)))
  have hnear : ∀ᶠ y in 𝓝 x, ‖gradVec u x‖ - η < I y :=
    hI.eventually (lt_mem_nhds (by change ‖gradVec u x‖ - η < inner ℝ e (gradVec u x); linarith))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := infDist x (boundary Ω)
  have hδ : 0 < δ := depth_pos hd hx
  have hKp : 0 < K := by linarith
  let a := min r (min ρ (δ / K))
  have ha : 0 < a := lt_min hr (lt_min hρ (div_pos hδ hKp))
  have haρ : a ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hKa : K * a ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ hKp]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have haδ : a ≤ δ := (show a ≤ K * a by nlinarith).trans hKa
  let b : ContDiffBump x := ⟨a / 4, a / 2, by positivity, by linarith⟩
  let β := b.normed volume
  let G : FluxField d m := fun y => β y • e
  have hG : ContDiff ℝ ∞ G := (b.contDiff_normed (μ := volume)).smul contDiff_const
  have hGsub : tsupport G ⊆ closedBall x (a / 2) := by
    rw [← b.tsupport_normed_eq (μ := volume)]
    exact closure_mono fun y hy => by
      by_contra h0
      exact hy (by simp [G, show β y = 0 from Function.notMem_support.mp h0])
  have hballΩ : ball x a ⊆ Ω.interior := by
    apply (ball_subset_ball haδ).trans
    dsimp [δ]
    rw [depth_eq hd hx]
    exact ball_infDist_compl_subset
  have hGa : tsupport G ⊆ ball x a :=
    hGsub.trans (closedBall_subset_ball (by linarith))
  have hGΩ := hGa.trans hballΩ
  obtain ⟨hLp, ψ, cψ, hψ, hbounds⟩ := hsolve x a ε G false (subset_closure hx)
    ha haρ hε hG hGa hGΩ
  change ClassicalNeumann Ω (adjoint (oscillating A ε)) (-(fluxDiv G)) 0 ψ at hψ
  have hβn (y : Point d) : 0 ≤ β y := b.nonneg_normed y
  have hβsupport : Function.support β ⊆ Ω.interior := by
    rw [b.support_normed_eq (μ := volume)]
    exact (ball_subset_ball (by linarith : a / 2 ≤ a)).trans hballΩ
  have hmass : (∫ y, β y ∂bulk Ω) = 1 := by
    rw [bulk, ← integral_indicator (domainOpen Ω).measurableSet,
      indicator_eq_self.2 hβsupport]
    exact b.integral_normed
  have hnorm : normLp 1 (bulk Ω) G = 1 := by
    rw [normLp, show exponent 1 = 1 by norm_num [exponent], lpNorm_one_eq_integral_norm
      hLp.aestronglyMeasurable]
    simp only [G, norm_smul, he, mul_one, Real.norm_of_nonneg (hβn _)]
    exact hmass
  obtain ⟨hJ, hQ, heq⟩ := shiftedPair ht hd (smoothOsc hAs ε) hg hq hu hψ hG hGΩ hmean c cψ
  have hface (y : Point d) (hy : y ∈ boundary Ω) :=
    hbounds y (frontier_subset_closure hy) (hKa.trans (infDist_le_dist_of_mem hy))
  have hJb : ∀ᵐ y ∂surface Ω,
      ‖inner ℝ (g y - c) (tangentArray Ω ψ y)‖ ≤ (L * C) * f y :=
    faceAE.mono fun y hy => by
      have hgrad := (hface y hy).2
      rw [hnorm, mul_one] at hgrad
      calc
        _ ≤ ‖g y - c‖ * ‖tangentArray Ω ψ y‖ := norm_inner_le_norm _ _
        _ ≤ ‖g y - c‖ * (L * (C * dist x y ^ (-(d : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((tangentBound ψ hy).trans
            (mul_le_mul_of_nonneg_left hgrad hL)) (norm_nonneg _)
        _ = _ := by dsimp [f]; ring
  have hQb : ∀ᵐ y ∂surface Ω,
      ‖inner ℝ (q y) (ψ y - cψ)‖ ≤ C * h y :=
    faceAE.mono fun y hy => by
      have hv := (hface y hy).1
      rw [hnorm, mul_one] at hv
      calc
        _ ≤ ‖q y‖ * ‖ψ y - cψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖q y‖ * (C * dist x y ^ (1 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = _ := by dsimp [h]; ring
  have hupper : (∫ y, inner ℝ (G y) (gradVec u y) ∂bulk Ω) ≤
      (L + 1) * C * ((∫ y, f y ∂surface Ω) + ∫ y, h y ∂surface Ω) := by
    rw [heq]
    have hj := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hJ.norm (hf.const_mul (L * C)) hJb)
    have hk := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hQ.norm (hh.const_mul C) hQb)
    rw [integral_const_mul, Real.norm_eq_abs] at hj hk
    have hfi := integral_nonneg (μ := surface Ω) (f := f) hfn
    have hhi := integral_nonneg (μ := surface Ω) (f := h) hhn
    nlinarith [neg_abs_le (∫ y, inner ℝ (g y - c) (tangentArray Ω ψ y) ∂surface Ω),
      le_abs_self (∫ y, inner ℝ (q y) (ψ y - cψ) ∂surface Ω),
      mul_nonneg hC.le hfi, mul_nonneg (mul_nonneg hL hC.le) hhi]
  have hlower : ‖gradVec u x‖ - η ≤ ∫ y, inner ℝ (G y) (gradVec u y) ∂bulk Ω := by
    have hβi := b.integrable_normed.mono_measure (μ := bulk Ω) Measure.restrict_le_self
    have htesti : Integrable (fun y => inner ℝ (G y) (gradVec u y)) (bulk Ω) :=
      bulkContinuousIntegrable (hG.continuous.continuousOn.inner (𝕜 := ℝ)
        (fun y hy => (gradContinuousAt (nearDiff hu.1 hy)).continuousWithinAt))
    calc
      _ = ∫ y, (‖gradVec u x‖ - η) * β y ∂bulk Ω := by rw [integral_const_mul, hmass, mul_one]
      _ ≤ _ := integral_mono_ae (hβi.const_mul _) htesti (.of_forall fun y => by
        change (_ - _) * β y ≤ inner ℝ (β y • e) (gradVec u y)
        rw [real_inner_smul_left, mul_comm (_ - η)]
        by_cases hy : y ∈ ball x (a / 2)
        · have hyr : y ∈ ball x r := ball_subset_ball
            ((show a / 2 ≤ a by linarith).trans (min_le_left _ _)) hy
          exact mul_le_mul_of_nonneg_left (hrsub hyr).le (hβn y)
        · have hbz : β y = 0 := Function.notMem_support.mp (by rwa [b.support_normed_eq])
          simp [hbz])
  linarith

private theorem surfaceKernel (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ B > 0, ∀ x ∈ Ω.interior,
      (∫ y, dist x y ^ (-(d : ℝ)) ∂surface Ω) ≤ B / infDist x (boundary Ω) := by
  obtain ⟨S, hS, hball⟩ := DomainSurfaceBall.proof Ω hd
  let B := 2 * S * (2 : ℝ) ^ (d - 1)
  refine ⟨B, by positivity, ?_⟩
  intro x hx
  let δ := infDist x (boundary Ω)
  have hδ : 0 < δ := depth_pos hd hx
  let r (n : ℕ) := δ * (2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let w (n : ℕ) := (r n ^ d)⁻¹
  let v (n : ℕ) := (ball x (r (n + 1))).indicator (fun _ : Point d => ENNReal.ofReal (w n))
  have hm (n : ℕ) : Measurable (v n) := measurable_const.indicator measurableSet_ball
  have hi : Integrable (fun y => dist x y ^ (-(d : ℝ))) (surface Ω) := by
    simpa only [norm_one, mul_one] using
      kernelIntegrable hd hx (-(d : ℝ)) (constNear (S := boundary Ω) (1 : ℝ))
  have hc : ∀ᵐ y ∂surface Ω,
      ENNReal.ofReal (dist x y ^ (-(d : ℝ))) ≤ ∑' n, v n y :=
    faceAE.mono fun y hy => by
      have hdy := infDist_le_dist_of_mem hy (x := x)
      obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near ((le_div_iff₀ hδ).2
        (by simpa [δ] using hdy)) (by norm_num : (1 : ℝ) < 2)
      have hlo' : r n ≤ dist x y := by
        simpa only [r, mul_comm δ] using (le_div_iff₀ hδ).mp hlo
      have hhi' : y ∈ ball x (r (n + 1)) := by
        simpa only [mem_ball, dist_comm y x, r, mul_comm δ] using (div_lt_iff₀ hδ).mp hhi
      calc
        _ ≤ v n y := by
          dsimp only [v]
          rw [indicator_of_mem hhi', Real.rpow_neg dist_nonneg, Real.rpow_natCast]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos (hr n) d)
            (pow_le_pow_left₀ (hr n).le hlo' d))
        _ ≤ _ := ENNReal.le_tsum (f := fun n => v n y) n
  have hterm (n : ℕ) : (∫⁻ y, v n y ∂surface Ω) ≤
      ENNReal.ofReal ((S * (2 : ℝ) ^ (d-1) / δ) * (1 / 2 : ℝ) ^ n) := by
    have hμ : surface Ω (ball x (r (n + 1))) ≤
        ENNReal.ofReal (S * r (n + 1) ^ (d - 1)) :=
      hball _ _ (reference Ω) x _ (hr _)
    dsimp only [v]
    rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]
    apply (mul_le_mul_right hμ _).trans_eq
    rw [← ENNReal.ofReal_mul (by dsimp [w]; positivity)]
    congr 1
    have he : r (n + 1) = 2 * r n := by simp [r, pow_succ]; ring
    have hdim : d = (d - 1) + 1 := by omega
    dsimp only [w]
    rw [he, show r n ^ d = r n ^ (d - 1) * r n by conv_lhs => rw [hdim, pow_succ],
      mul_pow (2 : ℝ) (r n)]
    rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by simp]
    calc
      _ = S * (2 : ℝ) ^ (d - 1) / r n := by field_simp [(hr n).ne']
      _ = _ := by dsimp [r]; rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring
  have hsum : (∫⁻ y, ENNReal.ofReal (dist x y ^ (-(d : ℝ))) ∂surface Ω) ≤
      ENNReal.ofReal (B / δ) := by
    apply (lintegral_mono_ae hc).trans
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    apply (ENNReal.tsum_le_tsum hterm).trans_eq
    have hgeom := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (S * (2 : ℝ) ^ (d - 1) / δ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom.summable, hgeom.tsum_eq]
    congr 1
    dsimp [B]
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity) hi.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem distBound (Ω : Domain d) :
    ∃ R > 0, ∀ x ∈ closure Ω.interior, ∀ y ∈ closure Ω.interior, dist x y ≤ R := by
  obtain ⟨r, hr, hb⟩ := Ω.bounded.closure.exists_pos_norm_lt
  exact ⟨2 * r, by positivity, fun x hx y hy =>
    (dist_le_norm_add_norm _ _).trans (by linarith [hb x hx, hb y hy])⟩

/-- The strip-volume bound gives an exponential tail for the log of inverse depth. -/
private theorem depthLogIntegrable (Ω : Domain d) (hd : 2 ≤ d) :
    Integrable (fun x => 1 + Real.log (2 + (infDist x (boundary Ω))⁻¹)) (bulk Ω) := by
  let δ := fun x => infDist x (boundary Ω)
  let H := fun x => max 0 (-Real.log (δ x))
  have hδm : Measurable δ := (continuous_infDist_pt (boundary Ω)).measurable
  have hHm : Measurable H := measurable_const.max ((Real.measurable_log.comp hδm).neg)
  have hHn : 0 ≤ᵐ[bulk Ω] H := .of_forall fun _ => le_max_left _ _
  obtain ⟨S, _, hS⟩ := FixedCollarVolume.proof Ω hd
  have ht (t : ℝ) (ht : 0 < t) : bulk Ω {x | t < H x} ≤ ENNReal.ofReal (S * Real.exp (-t)) := by
    rw [bulk, Measure.restrict_apply (measurableSet_lt measurable_const hHm)]
    refine (measure_mono ?_).trans (hS _ (Real.exp_pos _))
    rintro x ⟨hx, hxΩ⟩
    have hδ : 0 < δ x := depth_pos hd hxΩ
    have hlog : t < -Real.log (δ x) := (lt_max_iff.mp hx).resolve_left ht.not_gt
    have hexp : δ x < Real.exp (-t) := by
      rw [← Real.exp_log hδ, Real.exp_lt_exp]
      linarith
    refine ⟨hxΩ, ?_⟩
    have hfin : infEDist x (boundary Ω) ≠ ⊤ := by
      intro htop
      have : δ x = 0 := by simp [δ, Metric.infDist, htop]
      exact hδ.ne' this
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hexp
  have hHi : Integrable H (bulk Ω) := by
    refine ⟨hHm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hHn).2 ?_⟩
    rw [lintegral_eq_lintegral_meas_lt _ hHn hHm.aemeasurable]
    exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono ht)).trans_lt
      ((integrableOn_exp_neg_Ioi 0).const_mul S).lintegral_lt_top
  let : IsFiniteMeasure (bulk Ω) :=
    ⟨by
      rw [bulk, Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt Ω.bounded.isCompact_closure.measure_lt_top⟩
  refine (hHi.add (integrable_const (1 + Real.log 3))).mono'
    ((measurable_const.add (Real.measurable_log.comp (measurable_const.add hδm.inv)) :
      Measurable (fun x => 1 + Real.log (2 + (δ x)⁻¹))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (domainOpen Ω).measurableSet (μ := volume)] with x hx
  have hp : 0 < δ x := depth_pos hd hx
  have hlog0 := Real.log_nonneg (show 1 ≤ 2 + (δ x)⁻¹ by linarith [inv_nonneg.mpr hp.le])
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ 1 + Real.log (2 + (δ x)⁻¹))]
  have he : 2 + (δ x)⁻¹ ≤ 3 * Real.exp (H x) := by
    have h₁ : 1 ≤ Real.exp (H x) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact le_max_left _ _
    have h₂ : (δ x)⁻¹ ≤ Real.exp (H x) := by
      rw [← Real.exp_log (inv_pos.mpr hp), Real.exp_le_exp, Real.log_inv]
      exact le_max_right _ _
    linarith
  have he' := Real.log_le_log (show 0 < 2 + (δ x)⁻¹ by positivity) he
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at he'
  change 1 + Real.log (2 + (δ x)⁻¹) ≤ H x + (1 + Real.log 3)
  linarith
private theorem directionalBound (u : Field d m) (x v : Point d) :
    ‖fderiv ℝ u x v‖ ≤ ((d : ℝ) * Real.sqrt m) * (‖v‖ * ‖gradVec u x‖) := by
  classical
  let L := fderiv ℝ u x
  have he : (∑ i, v i • basis i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have hb (i : Fin d) : ‖L (basis i)‖ ≤ Real.sqrt m * ‖gradVec u x‖ :=
    (vecNormBound _ (norm_nonneg (gradVec u x))
      (fun j => PiLp.norm_apply_le (gradVec u x) (i, j))).trans_eq (by simp)
  change ‖L v‖ ≤ _
  conv_lhs => rw [← he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, ‖v‖ * (Real.sqrt m * ‖gradVec u x‖) := by
      exact Finset.sum_le_sum fun i _ => by
        rw [map_smul, norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (hb i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring
/-- Convexity interpolates the radii of interior balls along a segment. -/
private theorem segmentDepth (hd : 2 ≤ d) {x z : Point d}
    (hx : x ∈ Ω.interior) (hz : z ∈ Ω.interior) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1 - t) * infDist x (boundary Ω) + t * infDist z (boundary Ω) ≤
      infDist (x + t • (z - x)) (boundary Ω) := by
  let δ := infDist x (boundary Ω)
  let r := infDist z (boundary Ω)
  let s := (1 - t) * δ + t * r
  have hδ : 0 < δ := depth_pos hd hx
  have hr : 0 < r := depth_pos hd hz
  have hs : 0 < s := by
    dsimp [s]
    by_cases h : t = 0
    · simpa [h] using hδ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hδ.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hr)
  have he : x + t • (z - x) = (1 - t) • x + t • z := by module
  have hseg : x + t • (z - x) ∈ Ω.interior := by
    rw [he]
    exact Ω.convex hx hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hball : ball (x + t • (z - x)) s ⊆ Ω.interior := by
    intro y hy
    let v := y - (x + t • (z - x))
    have hv : ‖v‖ < s := by simpa [v, dist_eq_norm] using hy
    have hshift (p : Point d) (hp : p ∈ Ω.interior) :
        p + (infDist p (boundary Ω) / s) • v ∈ Ω.interior := by
      apply ball_infDist_compl_subset
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg (depth_pos hd hp).le hs.le), ← depth_eq hd hp]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
      exact mul_lt_mul_of_pos_left hv (depth_pos hd hp)
    have hy' := Ω.convex (hshift x hx) (hshift z hz) (sub_nonneg.mpr ht.2) ht.1
      (by ring : (1 - t) + t = 1)
    have hcoeff : (1 - t) * (δ / s) + t * (r / s) = 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← show s = (1-t)*δ+t*r from rfl,
        div_self hs.ne']
    change (1 - t) • (x + (δ / s) • v) + t • (z + (r / s) • v) ∈ Ω.interior at hy'
    rw [smul_add, smul_add, smul_smul, smul_smul,
      show ∀ a b c d : Point d, a + b + (c + d) = a + c + (b + d) from
        fun a b c d => by abel, ← add_smul, hcoeff, one_smul, ← he, add_sub_cancel] at hy'
    exact hy'
  rw [depth_eq hd hseg]
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hn : Ω.interiorᶜ.Nonempty := nonempty_compl.2
    (fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded))
  exact (le_infDist hn).2 fun y hy => le_of_not_gt fun h =>
    hy (hball (mem_ball.mpr (by simpa only [dist_comm] using h)))

private theorem logarithmicValue (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ V > 0, ∀ {m : ℕ} (u : Field d m) (M : ℝ), 0 ≤ M →
      SmoothNear (closure Ω.interior) u → Integrable u (bulk Ω) →
      (∫ x, u x ∂bulk Ω) = 0 →
      (∀ x ∈ Ω.interior, ‖gradVec u x‖ ≤ M / infDist x (boundary Ω)) →
      ∀ x ∈ Ω.interior, ‖u x‖ ≤
        (1 + (d : ℝ) * Real.sqrt m) * V * M * (1 + Real.log (2 + (infDist x (boundary Ω))⁻¹)) := by
  obtain ⟨z, hz⟩ := Ω.nonempty
  obtain ⟨R, hR, hdist⟩ := distBound Ω
  let δ := fun x => infDist x (boundary Ω)
  let L := fun x => 1 + Real.log (2 + (δ x)⁻¹)
  have hLi : Integrable L (bulk Ω) := depthLogIntegrable Ω hd
  have hL (x : Point d) : 1 ≤ L x := by
    dsimp [L]
    have hlog := Real.log_nonneg (show 1 ≤ 2 + (δ x)⁻¹ by
      have : 0 ≤ δ x := infDist_nonneg
      linarith [inv_nonneg.mpr this])
    linarith
  have hpos : 0 < volume Ω.interior := (domainOpen Ω).measure_pos volume Ω.nonempty
  have hlt : volume Ω.interior < ⊤ := (measure_mono subset_closure).trans_lt
    Ω.bounded.isCompact_closure.measure_lt_top
  let W := (volume Ω.interior).toReal
  have hW : 0 < W := ENNReal.toReal_pos hpos.ne' hlt.ne
  let c := min 1 (δ z / (R + 1)) / 2
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (lt_min one_pos (div_pos (depth_pos hd hz) (by positivity))) (by norm_num)
  have hc1 : 2 * c ≤ 1 := by dsimp [c]; linarith [min_le_left 1 (δ z / (R + 1))]
  have hcR : 2 * c * (R + 1) ≤ δ z := by
    apply (le_div_iff₀ (by positivity : 0 < R + 1)).mp
    dsimp [c]
    linarith [min_le_right 1 (δ z / (R + 1))]
  refine ⟨R / c * (1 + (∫ y, L y ∂bulk Ω) / W), ?_, ?_⟩
  · exact mul_pos (div_pos hR hc) (by
      have hh : 0 ≤ (∫ y, L y ∂bulk Ω) / W :=
        div_nonneg (integral_nonneg (fun y => zero_le_one.trans (hL y))) hW.le
      linarith)
  intro m u M hM hu hui hmean hgrad
  let N := (1 + (d : ℝ) * Real.sqrt m) * (R / c) * M
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hpath (x : Point d) (hx : x ∈ Ω.interior) : ‖u z - u x‖ ≤ N * L x := by
    let p := fun t : ℝ => x + t • (z - x)
    let J := fun t => fderiv ℝ u (p t) (z - x)
    have hδx : 0 < δ x := depth_pos hd hx
    have hδR : δ x ≤ R := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have hp : Ω.interior ≠ univ :=
        fun h => NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)
      obtain ⟨y, hy, _⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hp
      exact (infDist_le_dist_of_mem hy).trans (hdist x (subset_closure hx) y
        (frontier_subset_closure hy))
    have hp (t : ℝ) (ht : t ∈ Icc 0 1) : p t ∈ Ω.interior := by
      have he : p t = (1 - t) • x + t • z := by dsimp [p]; module
      rw [he]
      exact Ω.convex hx hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hlower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c * (δ x + t) ≤ δ (p t) := by
      have hseg := segmentDepth hd hx hz ht
      have hcδ : 2 * c * δ x ≤ δ z := by nlinarith
      have hct : 2 * c ≤ δ z := by nlinarith
      have h₁ : 2 * c * δ x ≤ (1 - t) * δ x + t * δ z := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ δ x - 2 * c * δ x by nlinarith),
          mul_nonneg ht.1 (sub_nonneg.mpr hcδ)]
      have h₂ : 2 * c * t ≤ (1 - t) * δ x + t * δ z := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hδx.le, mul_nonneg ht.1 (sub_nonneg.mpr hct)]
      change _ ≤ δ (p t) at hseg
      linarith
    have hpD (t : ℝ) : HasDerivAt p (z - x) t := by
      simpa [p] using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    have hJ (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (u ∘ p) (J t) t := by
      have ht' : t ∈ Icc 0 1 := by simpa using ht
      exact ((nearDiff hu (subset_closure (hp t ht'))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hpD t)
    have hJi : IntervalIntegrable J volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
      have hj : ContDiffAt ℝ ∞ (fderiv ℝ u) (p t) :=
        (nearDiff hu (subset_closure (hp t ht'))).fderiv_right (by simp)
      exact ((hj.continuousAt.comp (hpD t).continuousAt).clm_apply continuousAt_const).continuousWithinAt
    have hKi : IntervalIntegrable (fun t => N * (δ x + t)⁻¹) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.inv₀ ?_)
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
      exact (add_pos_of_pos_of_nonneg hδx ht'.1).ne'
    have hJb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖J t‖ ≤ N * (δ x + t)⁻¹ := by
      have hdir := directionalBound u (p t) (z - x)
      have hv : ‖z - x‖ ≤ R := by
        rw [← dist_eq_norm]
        exact hdist z (subset_closure hz) x (subset_closure hx)
      have hb := hgrad (p t) (hp t ht)
      have hh : M / δ (p t) ≤ M / (c * (δ x + t)) :=
        div_le_div_of_nonneg_left hM (by positivity [ht.1]) (hlower t ht)
      calc
        _ ≤ ((d : ℝ) * Real.sqrt m) * (R * (M / (c * (δ x + t)))) :=
          hdir.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hv (hb.trans hh) (norm_nonneg _) hR.le) (by positivity))
        _ = ((d : ℝ) * Real.sqrt m) * (R / c * M * (δ x + t)⁻¹) := by
          rw [div_eq_mul_inv M, mul_inv_rev, div_eq_mul_inv R]
          ring
        _ ≤ _ := by
          have hnon : 0 ≤ R / c * M * (δ x + t)⁻¹ := by positivity [ht.1]
          change _ ≤ (1 + (d : ℝ) * Real.sqrt m) * (R / c) * M * (δ x + t)⁻¹
          nlinarith
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hJ hJi
    change (∫ t in (0 : ℝ)..1, J t) = u (p 1) - u (p 0) at hFTC
    rw [show p 1 = z by dsimp [p]; module, show p 0 = x by simp [p]] at hFTC
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, ‖J t‖ := hFTC ▸ intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, N * (δ x + t)⁻¹ :=
        intervalIntegral.integral_mono_on zero_le_one hJi.norm hKi hJb
      _ ≤ N * L x := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left,
          integral_inv_of_pos (by simpa using hδx) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ hN
        have he : (1 + δ x) / δ x ≤ 2 + (δ x)⁻¹ := by
          rw [add_div, div_self hδx.ne', one_div]
          linarith
        have hl := Real.log_le_log (by positivity : 0 < (1 + δ x) / δ x) he
        simpa only [add_zero, add_comm (δ x) 1] using hl.trans (by dsimp only [L]; linarith)
  let : IsFiniteMeasure (bulk Ω) := ⟨by simpa [bulk] using hlt⟩
  have hconst : Integrable (fun _ : Point d => u z) (bulk Ω) := integrable_const _
  have hanchor : ‖u z‖ ≤ N * (∫ y, L y ∂bulk Ω) / W := by
    apply (le_div_iff₀ hW).2
    have heq : (∫ y, u z - u y ∂bulk Ω) = W • u z := by
      rw [integral_sub hconst hui, hmean, sub_zero, integral_const]
      simp [W, bulk, measureReal_def]
    have hbound := (norm_integral_le_integral_norm (μ := bulk Ω)
      (fun y => u z - u y)).trans
      (integral_mono_ae (hconst.sub hui).norm (hLi.const_mul N)
        ((ae_restrict_mem (domainOpen Ω).measurableSet).mono hpath))
    rw [heq, norm_smul, Real.norm_of_nonneg hW.le, integral_const_mul] at hbound
    linarith
  intro x hx
  calc
    ‖u x‖ ≤ ‖u z - u x‖ + ‖u z‖ := by
      rw [norm_sub_rev]
      simpa only [add_comm] using norm_le_insert' (u x) (u z)
    _ ≤ N * L x + N * (∫ y, L y ∂bulk Ω) / W := add_le_add (hpath x hx) hanchor
    _ ≤ _ := by
      change _ ≤ (1 + (d : ℝ) * Real.sqrt m) *
        (R / c * (1 + (∫ y, L y ∂bulk Ω) / W)) * M * L x
      have hmul := mul_le_mul_of_nonneg_left (hL x)
        (show 0 ≤ N * (∫ y, L y ∂bulk Ω) / W from
          div_nonneg (mul_nonneg hN (integral_nonneg fun y => zero_le_one.trans (hL y))) hW.le)
      calc
        _ ≤ N * L x + (N * (∫ y, L y ∂bulk Ω) / W) * L x :=
          add_le_add le_rfl (by simpa only [mul_one] using hmul)
        _ = _ := by dsimp [N]; ring

end LipNeumannData
open LipNeumannData

/-- Neumann boundary data estimate from the normalized smooth dipole and
the tangential Green identity. SZ16 L549–582, PROOF §3.3. -/
public theorem LipNeumannBoundary.of_inputs (hs : LipSmoothDipole.Stmt) : LipNeumannBoundary.Stmt := by
  intro d m Ω ell A hd hEll hAs
  obtain ⟨D, hD, hgrad⟩ := gradientEstimate (Ω := Ω) TangentialGreen.proof hs hd hEll hAs
  obtain ⟨B, hB, hkernel⟩ := surfaceKernel Ω hd
  obtain ⟨R, hR, hdist⟩ := distBound Ω
  obtain ⟨V, hV, hval⟩ := logarithmicValue Ω hd
  let P : ℝ := (1 + (d : ℝ) * Real.sqrt m) * V * (D * B * (1 + R))
  refine ⟨D + P, by positivity, ?_⟩
  intro ε g q u hε hg hq hu
  have hgLp := faceLp (nearContinuous hg)
  have hqLp := faceLp (nearContinuous hq)
  have hmean := compatibility TangentialGreen.proof hd (smoothOsc hAs ε) hg hq hu
  let M := lpNorm g ⊤ (surface Ω) + lpNorm q ⊤ (surface Ω)
  have hM : 0 ≤ M := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hG := hgrad hε hg hq hu hmean
  refine ⟨hgLp, hqLp, hmean, fun x hx => ⟨?_, ?_⟩⟩
  · intro c
    have hi := kernelIntegrable hd hx (-(d : ℝ)) (nearSub hg c)
    have hj := kernelIntegrable hd hx (1 - (d : ℝ)) hq
    refine ⟨hi, hj, (hG x hx c).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ P)) ?_)⟩
    exact add_nonneg (integral_nonneg fun y => by positivity)
      (integral_nonneg fun y => by positivity)
  · have hcoarse (z : Point d) (hz : z ∈ Ω.interior) :
        ‖gradVec u z‖ ≤ (D * B * (1 + R) * M) / infDist z (boundary Ω) := by
      let w := fun y : Point d => dist z y ^ (-(d : ℝ))
      have hw : Integrable w (surface Ω) := by
        simpa only [norm_one, mul_one] using
          kernelIntegrable hd hz (-(d : ℝ)) (constNear (S := boundary Ω) (1 : ℝ))
      have hgi := kernelIntegrable hd hz (-(d : ℝ)) hg
      have hqi := kernelIntegrable hd hz (1 - (d : ℝ)) hq
      have hlg := lpNorm_nonneg (f := g) (p := ⊤) (μ := surface Ω)
      have hlq := lpNorm_nonneg (f := q) (p := ⊤) (μ := surface Ω)
      have hbg : (∫ y, w y * ‖g y‖ ∂surface Ω) ≤
          lpNorm g ⊤ (surface Ω) * ∫ y, w y ∂surface Ω := by
        rw [← integral_const_mul]
        apply integral_mono_ae hgi (hw.const_mul _)
        filter_upwards [ae_le_lpNorm_exponent_top hgLp] with y hy
        exact (mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg dist_nonneg _)).trans_eq (mul_comm _ _)
      have hbq : (∫ y, dist z y ^ (1 - (d : ℝ)) * ‖q y‖ ∂surface Ω) ≤
          (R * lpNorm q ⊤ (surface Ω)) * ∫ y, w y ∂surface Ω := by
        rw [← integral_const_mul]
        apply integral_mono_ae hqi (hw.const_mul _)
        filter_upwards [ae_le_lpNorm_exponent_top hqLp, faceAE (Ω := Ω)] with y hq' hy
        have hp := (depth_pos hd hz).trans_le (infDist_le_dist_of_mem hy)
        rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
        calc
          _ ≤ R * w y * ‖q y‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hdist z (subset_closure hz) y (frontier_subset_closure hy))
            (Real.rpow_nonneg dist_nonneg _)) (norm_nonneg _)
          _ ≤ _ := (mul_le_mul_of_nonneg_left hq' (by dsimp [w]; positivity)).trans_eq (by ring)
      have hsum : lpNorm g ⊤ (surface Ω) + R * lpNorm q ⊤ (surface Ω) ≤ (1 + R) * M := by
        dsimp [M]
        nlinarith [mul_nonneg hR.le hlg]
      calc
        _ ≤ D * ((∫ y, w y * ‖g y‖ ∂surface Ω) +
          ∫ y, dist z y ^ (1 - (d : ℝ)) * ‖q y‖ ∂surface Ω) := by
          simpa only [sub_zero] using hG z hz 0
        _ ≤ D * ((lpNorm g ⊤ (surface Ω) + R * lpNorm q ⊤ (surface Ω)) *
            (∫ y, w y ∂surface Ω)) := by
          rw [add_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add hbg hbq) hD.le
        _ ≤ D * (((1 + R) * M) * (B / infDist z (boundary Ω))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsum (hkernel z hz)
            (by positivity) (by positivity)) hD.le
        _ = _ := by ring
    have hv := hval u (D * B * (1 + R) * M) (by positivity) hu.1 hu.2.2.2.1
      hu.2.2.2.2 hcoarse x hx
    have hlog : 0 ≤ 1 + Real.log (2 + (infDist x (boundary Ω))⁻¹) := by
      have hn : 0 ≤ infDist x (boundary Ω) := infDist_nonneg
      have := Real.log_nonneg (show 1 ≤ 2 + (infDist x (boundary Ω))⁻¹ by
        linarith [inv_nonneg.mpr hn])
      linarith
    exact hv.trans ((show _ = P * M * (1 + Real.log (2 + (infDist x (boundary Ω))⁻¹)) by
      dsimp [P]; ring).le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hM) hlog))

end BoundaryLayers
