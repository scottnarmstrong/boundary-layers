/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Statements.Found.Surface
public import BoundaryLayers.Statements.Found.Class
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Divergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bulk integration by parts. SLN L13641–13665 and L15954–15961. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

namespace BoundaryLayers

private theorem integrableOn_carrier {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D K : Set (Point d)} {f : Point d → F}
    {μ : Measure (Point d)} [IsFiniteMeasureOnCompacts μ]
    (hK : IsCompact K) (hc : ContinuousOn f (closure D))
    (hz : ∀ x ∈ closure D, x ∉ K → f x = 0) : IntegrableOn f D μ := by
  have hDK : IsCompact (closure D ∩ K) := hK.inter_left isClosed_closure
  have hi := (hc.mono inter_subset_left).integrableOn_compact (μ := μ) hDK
  have ha : ∀ᵐ x ∂μ.restrict D, x ∈ closure D :=
    ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem isClosed_closure.measurableSet)
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero
    (s := closure D ∩ K) (μ := μ.restrict D)
  · exact hi.mono_measure Measure.restrict_le_self
  · filter_upwards [ha] with x hcl hnot
    exact hz x hcl fun hk => hnot ⟨hcl, hk⟩

private theorem smooth_flux {d m : ℕ} {U : Set (Point d)} {A : Coeff d m} {u : Field d m}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) U) (i : Fin d) :
    ContDiffOn ℝ ∞ (flux A u i) U := by
  have hdu (j : Fin d) : ContDiffOn ℝ ∞ (derivCoord j u) U :=
    (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  apply (contDiffOn_euclidean).2
  intro α
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) U
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    (hA i j α β).mul ((contDiffOn_euclidean.mp (hdu j)) β)

private theorem gradientPair_rows {d m : ℕ} (A : Coeff d m) (u v : Field d m)
    (x : Point d) : gradientPair A (gradVec u) (gradVec v) x =
      ∑ i, inner ℝ (flux A u i x) (derivCoord i v x) := by
  simp only [gradientPair, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]
  rfl

private theorem product_div {d m : ℕ} {A : Coeff d m} {u v : Field d m}
    {x : Point d} (hv : DifferentiableAt ℝ v x)
    (hf : ∀ i, DifferentiableAt ℝ (flux A u i) x) :
    let P : FluxField d 1 := fun y => vec fun i => inner ℝ (flux A u i.1 y) (v y)
    fluxDiv P x =
      vec fun _ => gradientPair A (gradVec u) (gradVec v) x - inner ℝ (ellipticOp A u x) (v x) := by
  intro P
  have hrow (i : Fin d) :
      fluxRow P i = fun y => vec fun _ : Fin 1 => inner ℝ (flux A u i y) (v y) := rfl
  let L : ℝ →L[ℝ] Value 1 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (vec fun _ : Fin 1 => 1)
  have hL (r : ℝ) : L r = vec (fun _ : Fin 1 => r) := by
    ext j
    change r * 1 = r
    exact mul_one r
  ext a
  simp only [fluxDiv, hrow, derivCoord]
  simp_rw [← hL]
  have hder (i : Fin d) :
      fderiv ℝ (fun y => L (inner ℝ (flux A u i y) (v y))) x (basis i) =
        L (inner ℝ (flux A u i x) (derivCoord i v x) +
          inner ℝ (derivCoord i (flux A u i) x) (v x)) := by
    change fderiv ℝ (L ∘ fun y => inner ℝ (flux A u i y) (v y)) x (basis i) = _
    rw [(L.hasFDerivAt.comp x (((hf i).inner ℝ hv).hasFDerivAt)).fderiv]
    exact congrArg L (fderiv_inner_apply ℝ (hf i) hv (basis i))
  simp_rw [hder, hL]
  change PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) a (∑ i, _) = _
  rw [map_sum]
  change (∑ i, (inner ℝ (flux A u i x) (derivCoord i v x) +
      inner ℝ (derivCoord i (flux A u i) x) (v x))) = _
  rw [Finset.sum_add_distrib]
  simp only [ellipticOp, inner_neg_left, sum_inner, sub_neg_eq_add]
  rw [gradientPair_rows]
  rfl

private theorem green_from_divergence (hdiv : DomainDivergence.Stmt) : DomainGreen.Stmt := by
  intro d m Ω D n hd hD A u v hA hu hv hcompact
  obtain ⟨U, hU, hDU, hu⟩ := hu
  obtain ⟨V, hV, hDV, hv⟩ := hv
  choose W hW hDW hA using hA
  let T := U ∩ V ∩ ⋂ i, ⋂ j, ⋂ α, ⋂ β, W i j α β
  have hT : IsOpen T := (hU.inter hV).inter <|
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => hW i j α β
  have hDT : closure D ⊆ T := fun x hx =>
    ⟨⟨hDU hx, hDV hx⟩, by simp only [mem_iInter]; exact fun i j α β => hDW i j α β hx⟩
  have huT : ContDiffOn ℝ ∞ u T := hu.mono (inter_subset_left.trans inter_subset_left)
  have hvT : ContDiffOn ℝ ∞ v T := hv.mono (inter_subset_left.trans inter_subset_right)
  have hf (i : Fin d) : ContDiffOn ℝ ∞ (flux A u i) T :=
    smooth_flux hT huT (fun a b α β => (hA a b α β).mono fun x hx =>
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx.2 a) b) α) β) i
  let P : FluxField d 1 := fun x => vec fun i => inner ℝ (flux A u i.1 x) (v x)
  have hP : SmoothNear (closure D) P :=
    ⟨T, hT, hDT, contDiffOn_euclidean.mpr fun i => (hf i.1).inner ℝ hvT⟩
  let g := gradientPair A (gradVec u) (gradVec v)
  let f := fun x => inner ℝ (ellipticOp A u x) (v x)
  let b := fun x => inner ℝ (conormal A (n x) u x) (v x)
  have hPdiv : EqOn (fluxDiv P) (fun x => vec fun _ => g x - f x) (closure D) := by
    intro x hx
    exact product_div ((hvT.contDiffAt (hT.mem_nhds (hDT hx))).differentiableAt (by simp))
      (fun i => ((hf i).contDiffAt (hT.mem_nhds (hDT hx))).differentiableAt (by simp))
  have hPb (x : Point d) : normalFlux n P x = vec fun _ => b x := by
    ext a
    simp only [normalFlux, b, conormal, sum_inner, real_inner_smul_left]
    change PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) a (∑ i, _) = _
    rw [map_sum]
    rfl
  have hgc : ContinuousOn g (closure D) := by
    apply ContinuousOn.mono _ hDT
    have hg' (x : Point d) : g x =
        ∑ i, inner ℝ (flux A u i x) (derivCoord i v x) := by
      exact gradientPair_rows A u v x
    change ContinuousOn g T
    rw [show g = _ from funext hg']
    exact continuousOn_finsetSum _ fun i _ => (hf i).continuousOn.inner
      ((hvT.continuousOn_fderiv_of_isOpen hT (by simp)).clm_apply continuousOn_const)
  have hfc : ContinuousOn f (closure D) := by
    apply ContinuousOn.mono _ hDT
    change ContinuousOn (fun x => inner ℝ (ellipticOp A u x) (v x)) T
    apply ContinuousOn.inner _ hvT.continuousOn
    exact (continuousOn_finsetSum _ fun i _ =>
      ((hf i).continuousOn_fderiv_of_isOpen hT (by simp)).clm_apply continuousOn_const).neg
  have hu0 (x : Point d) (hx : x ∉ tsupport u) (i : Fin d) : flux A u i x = 0 := by
    ext α
    simp [flux, vec, derivCoord, fderiv_of_notMem_tsupport ℝ hx]
  have hfluxsupp (i : Fin d) : tsupport (flux A u i) ⊆ tsupport u :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact hx (hu0 x hn i)) (isClosed_tsupport _)
  have hu_vanish (x : Point d) (hx : x ∉ tsupport u) : P x = 0 ∧ g x = 0 ∧ f x = 0 := by
    have hG : gradVec u x = 0 := by
      ext ia
      simp [gradVec, vec, derivCoord, fderiv_of_notMem_tsupport ℝ hx]
    have hAu : actOnGradient A (gradVec u) x = 0 := by
      ext ia
      simp [actOnGradient, vec, hG]
    refine ⟨?_, by simp [g, gradientPair, hAu], ?_⟩
    · ext ia
      simp [P, vec, hu0 x hx]
    · simp [f, ellipticOp, derivCoord,
        fun i => fderiv_of_notMem_tsupport ℝ (fun hi => hx (hfluxsupp i hi))]
  have hv_vanish (x : Point d) (hx : x ∉ tsupport v) : P x = 0 ∧ g x = 0 ∧ f x = 0 := by
    have hv0 : v x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    have hG : gradVec v x = 0 := by
      ext ia
      simp [gradVec, vec, derivCoord, fderiv_of_notMem_tsupport ℝ hx]
    refine ⟨?_, by simp [g, gradientPair, hG], by simp [f, hv0]⟩
    ext ia
    simp [P, vec, hv0]
  have hcar (K : Set (Point d)) (hK : IsCompact K)
      (hvan : ∀ x, x ∉ K → P x = 0 ∧ g x = 0 ∧ f x = 0) :
      HasCompactSupport P ∧ IntegrableOn g D ∧ IntegrableOn f D := by
    have hp : tsupport P ⊆ K :=
      closure_minimal (fun x hx => by
        by_contra hn
        exact hx (hvan x hn).1) hK.isClosed
    exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hp,
      integrableOn_carrier hK hgc fun x _ hx => (hvan x hx).2.1,
      integrableOn_carrier hK hfc fun x _ hx => (hvan x hx).2.2⟩
  have hc : (Bornology.IsBounded D ∨ HasCompactSupport P) ∧
      IntegrableOn g D ∧ IntegrableOn f D := by
    rcases hcompact with hb | hu | hv
    · have hK := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hb.closure⟩
      exact ⟨Or.inl hb, integrableOn_carrier hK hgc (fun _ hx hn => (hn hx).elim),
        integrableOn_carrier hK hfc (fun _ hx hn => (hn hx).elim)⟩
    · obtain ⟨hp, hi, hj⟩ := hcar _ hu hu_vanish
      exact ⟨Or.inr hp, hi, hj⟩
    · obtain ⟨hp, hi, hj⟩ := hcar _ hv hv_vanish
      exact ⟨Or.inr hp, hi, hj⟩
  obtain ⟨hdivI, hbI, heq⟩ := hdiv Ω D n hd hD P hP hc.1
  let L : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hbL : (fun x => L (normalFlux n P x)) = b := funext fun x => by rw [hPb]; rfl
  have hb : Integrable b (domainSurface D) := hbL ▸ L.integrable_comp hbI
  have hL : (∫ x in D, g x - f x) = ∫ x, b x ∂domainSurface D := by
    have he := congrArg L heq
    rw [← L.integral_comp_comm hdivI, ← L.integral_comp_comm hbI, hbL] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (μ := volume)
      (show D ⊆ closure D from subset_closure) (ae_restrict_mem isClosed_closure.measurableSet)]
      with x hx
    rw [hPdiv hx]
    rfl
  rw [integral_sub hc.2.1 hc.2.2] at hL
  exact ⟨hc.2.1, hc.2.2, hb, by linarith⟩

/-- Green's first identity with the full tensor and outward conormal, SLN L15954–15961. -/
public theorem DomainGreen.of_inputs (harea : GraphSurfaceArea.Stmt)
    (hball : DomainSurfaceBall.Stmt) : DomainGreen.Stmt :=
  green_from_divergence (DomainDivergence.of_inputs harea hball)

end BoundaryLayers
