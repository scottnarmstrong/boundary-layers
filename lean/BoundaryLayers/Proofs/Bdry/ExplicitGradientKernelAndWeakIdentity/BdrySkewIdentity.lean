/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Potential
public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.BdryKernelDivergence
import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.BdryKernelBounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Weak divergence of the skew convolution, PROOF §5.2.
Compare the periodic flux conditions in SZ16 L736–746 and the skew identity
in SLN L1985–2001. -/

open MeasureTheory Set Metric
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem domain_open (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hD, _⟩ := Ω.definingFunction
  rw [hD]
  exact isOpen_lt hρ.continuous continuous_const

private theorem smooth_row {B : FluxField d m} {U : Set (Point d)}
    (hB : ContDiffOn ℝ ∞ B U) (i : Fin d) :
    ContDiffOn ℝ ∞ (fluxRow B i) U :=
  contDiffOn_euclidean.mpr fun a => (contDiffOn_euclidean.mp hB) (i, a)

private def extendedRow (Ω : Domain d) (B : FluxField d m) (i : Fin d) : Field d m :=
  Ω.interior.indicator (fluxRow B i)

private theorem extendedRow_measurable {Ω : Domain d} {B : FluxField d m}
    (hB : SmoothNear (closure Ω.interior) B) (i : Fin d) :
    Measurable (extendedRow Ω B i) := by
  classical
  obtain ⟨U, _, hU, hb⟩ := hB
  have hr := (smooth_row hb i).continuousOn.mono (subset_closure.trans hU)
  exact hr.measurable_piecewise continuousOn_const (domain_open Ω).measurableSet

private theorem compact_domain (Ω : Domain d) : IsCompact (closure Ω.interior) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure

private theorem extendedRow_bound {Ω : Domain d} {B : FluxField d m}
    (hB : SmoothNear (closure Ω.interior) B) (i : Fin d) :
    ∃ C ≥ 0, ∀ y, ‖extendedRow Ω B i y‖ ≤ C := by
  obtain ⟨U, _, hU, hb⟩ := hB
  obtain ⟨C, hC⟩ := (compact_domain Ω).exists_bound_of_continuousOn
    ((smooth_row hb i).continuousOn.mono hU)
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ Ω.interior
  · exact (by simpa [extendedRow, hy] using hC y (subset_closure hy) : _ ≤ C).trans
      (le_max_left _ _)
  · simp [extendedRow, hy]

private theorem extendedRow_support (Ω : Domain d) (B : FluxField d m) (i : Fin d) :
    HasCompactSupport (extendedRow Ω B i) :=
  HasCompactSupport.of_support_subset_isCompact (compact_domain Ω)
    (support_indicator_subset.trans subset_closure)

private theorem div_pairing (hdiv : DomainDivergence.Stmt)
    {Ω : Domain d} (hd : 2 ≤ d) {B : FluxField d m}
    (hB : SmoothNear (closure Ω.interior) B)
    (hD : EqOn (fluxDiv B) 0 Ω.interior)
    (hN : EqOn (normalFlux Ω.normal B) 0 (boundary Ω))
    {v : Field d m} (hv : ContDiff ℝ ∞ v) :
    (∫ y, ∑ l, inner ℝ (extendedRow Ω B l y) (derivCoord l v y)) = 0 := by
  let P : FluxField d 1 := fun y => vec fun i => inner ℝ (fluxRow B i.1 y) (v y)
  let p : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  let L : ℝ →L[ℝ] Value 1 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (vec fun _ => 1)
  have hL (r : ℝ) : L r = vec (fun _ => r) := by
    ext a
    change r * 1 = r
    exact mul_one r
  have hrow (l : Fin d) : fluxRow P l = fun y => vec fun _ =>
      inner ℝ (fluxRow B l y) (v y) := rfl
  obtain ⟨U, hU, hclU, hBU⟩ := hB
  have hP : SmoothNear (closure Ω.interior) P :=
    ⟨U, hU, hclU, contDiffOn_euclidean.mpr fun i =>
      (smooth_row hBU i.1).inner ℝ hv.contDiffOn⟩
  have hclass : InDomainClass Ω Ω.interior Ω.normal := by
    left
    refine ⟨1, le_rfl, 0, ?_, ?_⟩
    · simp [dilatedDomain]
    · intro x _
      simp
  obtain ⟨hi, hsurf, heq⟩ := hdiv Ω Ω.interior Ω.normal hd hclass P hP (Or.inl Ω.bounded)
  have hbulk : EqOn (fun x => p (fluxDiv P x))
      (fun x => ∑ l, inner ℝ (fluxRow B l x) (derivCoord l v x)) Ω.interior := by
    intro x hx
    have hdiffV := hv.differentiable (by simp) x
    have hdiffB (l : Fin d) := ((smooth_row hBU l).contDiffAt
      (hU.mem_nhds (hclU (subset_closure hx)))).differentiableAt (by simp)
    have hderiv (l : Fin d) :
        derivCoord l (fluxRow P l) x =
        L (inner ℝ (fluxRow B l x) (derivCoord l v x) +
          inner ℝ (derivCoord l (fluxRow B l) x) (v x)) := by
      rw [hrow l]
      simp_rw [← hL]
      change fderiv ℝ (L ∘ fun y => inner ℝ (fluxRow B l y) (v y)) x (basis l) = _
      rw [(L.hasFDerivAt.comp x (((hdiffB l).inner ℝ hdiffV).hasFDerivAt)).fderiv]
      exact congrArg L (fderiv_inner_apply ℝ (hdiffB l) hdiffV (basis l))
    simp only [fluxDiv, map_sum, hderiv, hL]
    change (∑ l, (inner ℝ (fluxRow B l x) (derivCoord l v x) +
      inner ℝ (derivCoord l (fluxRow B l) x) (v x))) = _
    rw [Finset.sum_add_distrib, ← sum_inner]
    change _ + inner ℝ (fluxDiv B x) (v x) = _
    simp [hD hx]
  have hboundary : EqOn (fun x => p (normalFlux Ω.normal P x)) 0 (boundary Ω) := by
    intro x hx
    have hn : p (normalFlux Ω.normal P x) = inner ℝ (normalFlux Ω.normal B x) (v x) := by
      simp only [normalFlux, hrow, map_sum, map_smul, sum_inner, real_inner_smul_left]
      rfl
    change p (normalFlux Ω.normal P x) = 0
    rw [hn, hN hx]
    simp
  have h0 : (∫ x, p (normalFlux Ω.normal P x) ∂domainSurface Ω.interior) = 0 := by
    rw [← integral_zero (α := Point d) (μ := domainSurface Ω.interior) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      isClosed_frontier.measurableSet] with x hx using hboundary hx
  have hweak : (∫ x in Ω.interior, ∑ l, inner ℝ (fluxRow B l x) (derivCoord l v x)) = 0 := by
    rw [← setIntegral_congr_fun (domain_open Ω).measurableSet hbulk, p.integral_comp_comm hi,
      heq, ← p.integral_comp_comm hsurf, h0]
  rw [← hweak, ← integral_indicator (domain_open Ω).measurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ Ω.interior <;> simp [extendedRow, hx]

private theorem supported_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : Point d → E} (hb : Measurable b) (hs : HasCompactSupport b)
    {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C) : Integrable b := by
  have : IsFiniteMeasure ((volume : Measure (Point d)).restrict (tsupport b)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hs.measure_lt_top (μ := volume)⟩
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport b)).mp
  exact (integrable_const C : Integrable (fun _ : Point d => C)
    (volume.restrict (tsupport b))).mono' hb.aestronglyMeasurable (Filter.Eventually.of_forall hC)

private theorem cutoff_integrable {k : Point d → ℝ} (hk : LocallyIntegrable k volume) (R : ℝ) :
    Integrable ((closedBall (0 : Point d) R).indicator k) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (hk.integrableOn_isCompact (isCompact_closedBall _ _))

private theorem convolution_at {k : Point d → ℝ} {b : Field d m}
    (hk : LocallyIntegrable k volume) (hkm : Measurable k) (hb : Measurable b)
    (hs : HasCompactSupport b) {C : ℝ} (hC : ∀ y, ‖b y‖ ≤ C) (x : Point d) :
    Integrable (fun y => k (x - y) • b y) := by
  obtain ⟨R, _, hR⟩ := hs.isBounded.exists_pos_norm_lt
  let K := (closedBall (0 : Point d) (‖x‖ + R)).indicator k
  have hK : Integrable K := cutoff_integrable hk _
  have ht := hK.norm.comp_sub_left x
  refine (ht.const_mul C).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (hkm.comp (measurable_const.sub measurable_id)).smul hb
  · filter_upwards with y
    change ‖k (x - y) • b y‖ ≤ C * ‖K (x - y)‖
    by_cases hy : y ∈ tsupport b
    · have hyK : x - y ∈ closedBall (0 : Point d) (‖x‖ + R) :=
        mem_closedBall_zero_iff.mpr ((norm_sub_le x y).trans (by gcongr; exact (hR _ hy).le))
      rw [norm_smul, show K (x - y) = k (x - y) from indicator_of_mem hyK _]
      exact (mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero, norm_zero]
      exact mul_nonneg ((norm_nonneg (b y)).trans (hC y)) (norm_nonneg _)

private theorem shifted_pair_integrable {k : Point d → ℝ} {b q : Field d m}
    (hk : LocallyIntegrable k volume) (hkm : Measurable k)
    (hb : Measurable b) (hib : Integrable b) (hsb : HasCompactSupport b)
    (hq : Continuous q) (hsq : HasCompactSupport q) :
    Integrable (fun p : Point d × Point d => k p.2 * inner ℝ (b p.1) (q (p.2 + p.1)))
      (volume.prod volume) := by
  obtain ⟨C, hC⟩ := hq.bounded_above_of_compact_support hsq
  obtain ⟨Rb, _, hRb⟩ := hsb.isBounded.exists_pos_norm_lt
  obtain ⟨Rq, _, hRq⟩ := hsq.isBounded.exists_pos_norm_lt
  let K := (closedBall (0 : Point d) (Rq + Rb)).indicator k
  have hK : Integrable K := cutoff_integrable hk _
  refine ((hib.norm.mul_prod hK.norm).const_mul C).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (hkm.comp measurable_snd).mul <|
      (continuous_fst.inner continuous_snd).measurable.comp
        ((hb.comp measurable_fst).prodMk
          (hq.measurable.comp (measurable_snd.add measurable_fst)))
  · filter_upwards with p
    change ‖k p.2 * inner ℝ (b p.1) (q (p.2 + p.1))‖ ≤ C * (‖b p.1‖ * ‖K p.2‖)
    by_cases hb' : p.1 ∈ tsupport b
    · by_cases hq' : p.2 + p.1 ∈ tsupport q
      · have hK' : p.2 ∈ closedBall (0 : Point d) (Rq + Rb) := by
          apply mem_closedBall_zero_iff.mpr
          calc
            ‖p.2‖ = ‖(p.2 + p.1) - p.1‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖p.2 + p.1‖ + ‖p.1‖ := norm_sub_le _ _
            _ ≤ _ := add_le_add (hRq _ hq').le (hRb _ hb').le
        rw [norm_mul, show K p.2 = k p.2 from indicator_of_mem hK' _]
        calc
          _ ≤ ‖k p.2‖ * (‖b p.1‖ * ‖q (p.2 + p.1)‖) := by
            gcongr
            exact norm_inner_le_norm _ _
          _ ≤ ‖k p.2‖ * (‖b p.1‖ * C) := by gcongr; exact hC _
          _ = _ := by ring
      · rw [image_eq_zero_of_notMem_tsupport hq', inner_zero_right, mul_zero, norm_zero]
        exact mul_nonneg ((norm_nonneg (q 0)).trans (hC 0)) (by positivity)
    · rw [image_eq_zero_of_notMem_tsupport hb', inner_zero_left, mul_zero, norm_zero,
        norm_zero, zero_mul, mul_zero]

private theorem translate_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Point d → E} (hv : Differentiable ℝ v) (y z : Point d) :
    fderiv ℝ (fun t => v (t + y)) z = fderiv ℝ v (z + y) := by
  have h := (hv (z + y)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const y)
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h.fderiv

private theorem kernel_test (hd : 2 ≤ d) {v : Field d m} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (b : Value m) (y : Point d) :
    (∫ z, ∑ l, bdryLaplaceGradient z l *
      inner ℝ b (derivCoord l v (z + y))) = -inner ℝ b (v y) := by
  let f := fun z => inner ℝ b (v (z + y))
  have hf : ContDiff ℝ ∞ f := contDiff_const.inner ℝ (hv.comp (contDiff_id.add contDiff_const))
  have hfc : HasCompactSupport f :=
    (hvc.comp_homeomorph (Homeomorph.addRight y)).comp_left (inner_zero_right b)
  have hdiff := hv.differentiable (by simp)
  have hp (z : Point d) :
      fderiv ℝ f z (bdryLaplaceGradient z) =
        ∑ l, bdryLaplaceGradient z l * inner ℝ b (derivCoord l v (z + y)) := by
    have hsum : (∑ l, bdryLaplaceGradient z l • basis l) = bdryLaplaceGradient z := by
      simpa [basis] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (bdryLaplaceGradient z)
    change fderiv ℝ ((innerSL ℝ b) ∘ fun t => v (t + y)) z (bdryLaplaceGradient z) = _
    have hdiffT : DifferentiableAt ℝ (fun t => v (t + y)) z :=
      (hdiff (z + y)).comp z (differentiableAt_id.add_const y)
    rw [((innerSL ℝ b).hasFDerivAt.comp z hdiffT.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, translate_fderiv hdiff]
    conv_lhs => rw [← hsum]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, derivCoord]
  simpa only [hp, f, zero_add] using (BdryKernelDivergence.proof d hd f hf hfc).2

/-- The whole-space weak skew identity from the domain divergence theorem. -/
public theorem BdrySkewIdentity.of_inputs (hdiv : DomainDivergence.Stmt) :
    BdrySkewIdentity.Stmt := by
  classical
  intro d m Ω hd B hB hD hN
  let J := extendedRow Ω B
  let k := fun (l : Fin d) (z : Point d) => bdryLaplaceGradient z l
  let T := fun (l i : Fin d) (x : Point d) => ∫ y, k l (x - y) • J i y
  have hmD := (domain_open Ω).measurableSet
  have hmJ (i : Fin d) : Measurable (J i) := extendedRow_measurable hB i
  have hsJ (i : Fin d) : HasCompactSupport (J i) := extendedRow_support Ω B i
  choose C _ hC using fun i => extendedRow_bound hB i
  have hiJ (i : Fin d) : Integrable (J i) := supported_integrable (hmJ i) (hsJ i) (hC i)
  obtain ⟨_, _, hloc, _, _⟩ := BdryKernelBounds.proof d hd
  have hmk (l : Fin d) : Measurable (k l) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) l).continuous.measurable.comp bdryKernel_measurable
  have hlk (l : Fin d) : LocallyIntegrable (k l) volume := by
    intro x
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) l).integrableAtFilter_comp (hloc x)
  have hT (l i : Fin d) (x : Point d) : Integrable (fun y => k l (x - y) • J i y) :=
    convolution_at (hlk l) (hmk l) (hmJ i) (hsJ i) (hC i) x
  have hTb (l i : Fin d) (x : Point d) :
      Integrable (fun y => k l (x - y) • fluxRow B i y) (bulk Ω) := by
    apply (integrable_indicator_iff hmD).mp
    simpa only [J, extendedRow, indicator_smul] using hT l i x
  have hT_eq (l i : Fin d) (x : Point d) :
      T l i x = ∫ y, k l (x - y) • fluxRow B i y ∂bulk Ω := by
    simp only [T, J, extendedRow, ← indicator_smul, integral_indicator hmD, bulk]
  have hS (l i : Fin d) (x : Point d) :
      bdrySkewPotential Ω B l i x = T l i x - T i l x := by
    rw [hT_eq, hT_eq, bdrySkewPotential, integral_sub (hTb l i x) (hTb i l x)]
  refine ⟨fun l i x => (hTb l i x).sub (hTb i l x), ?_, ?_⟩
  · intro l i
    have hmT (a b : Fin d) : StronglyMeasurable (T a b) := by
      have hm : Measurable (fun p : Point d × Point d => k a (p.1 - p.2) • J b p.2) := by
        exact ((hmk a).comp (measurable_fst.sub measurable_snd)).smul
          ((hmJ b).comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    refine ⟨?_, ?_⟩
    · rw [show bdrySkewPotential Ω B l i = T l i - T i l from funext (hS l i)]
      exact ((hmT l i).sub (hmT i l)).aestronglyMeasurable
    · funext x
      simp [hS, neg_sub]
  intro i v hv hvc
  let q := fun (l : Fin d) => derivCoord l v
  let F := fun (a b l : Fin d) (p : Point d × Point d) =>
    k a (p.2 - p.1) * inner ℝ (J b p.1) (q l p.2)
  let G := fun (a b l : Fin d) (p : Point d × Point d) =>
    k a p.2 * inner ℝ (J b p.1) (q l (p.2 + p.1))
  let W := fun (a b l : Fin d) (x : Point d) => inner ℝ (T a b x) (q l x)
  have hq (l : Fin d) : Continuous (q l) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqs (l : Fin d) : HasCompactSupport (q l) := hvc.fderiv_apply (𝕜 := ℝ) (basis l)
  have hiG (a b l : Fin d) : Integrable (G a b l) (volume.prod volume) :=
    shifted_pair_integrable (hlk a) (hmk a) (hmJ b) (hiJ b) (hsJ b) (hq l) (hqs l)
  have hiF (a b l : Fin d) : Integrable (F a b l) (volume.prod volume) := by
    simpa only [Function.comp_def, F, G, sub_add_cancel] using
      (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hiG a b l)
  have hW (a b l : Fin d) (x : Point d) : W a b l x = ∫ y, F a b l (y, x) := by
    change inner ℝ (∫ y, k a (x - y) • J b y) (q l x) = _
    rw [real_inner_comm, ← integral_inner (hT a b x)]
    congr 1
    funext y
    simp only [F, real_inner_smul_right, real_inner_comm (J b y) (q l x)]
  have hiW (a b l : Fin d) : Integrable (W a b l) := by
    rw [show W a b l = _ from funext (hW a b l)]
    exact (hiF a b l).integral_prod_right
  have htransfer (a b l : Fin d) : (∫ x, W a b l x) = ∫ p, G a b l p := by
    simp_rw [hW]
    rw [← integral_prod_symm _ (hiF a b l)]
    have he : MeasurePreserving (MeasurableEquiv.shearSubRight (Point d))
        (volume.prod volume) (volume.prod volume) := measurePreserving_prod_sub volume volume
    convert he.integral_comp' (G a b l) using 1
    congr 1
    funext p
    change F a b l p = G a b l (p.1, p.2 - p.1)
    simp only [F, G, sub_add_cancel]
  have hfirst : (∑ l, ∫ x, W l i l x) = -(∫ y, inner ℝ (J i y) (v y)) := by
    have horder : (∑ l, ∫ x, W l i l x) = ∑ l, ∫ y, ∫ z, G l i l (y, z) :=
      Finset.sum_congr rfl fun l _ => (htransfer l i l).trans (integral_prod _ (hiG l i l))
    rw [horder]
    rw [← integral_finsetSum _ fun l _ => (hiG l i l).integral_prod_left, ← integral_neg]
    congr 1
    funext y
    have hshift (l : Fin d) :
        Integrable (fun z => G l i l (y, z)) := by
      -- The translated test has compact support and the kernel is locally integrable.
      have hq' : Continuous (fun z => inner ℝ (J i y) (q l (z + y))) :=
        continuous_const.inner ((hq l).comp (continuous_id.add continuous_const))
      have hs' : HasCompactSupport (fun z => inner ℝ (J i y) (q l (z + y))) :=
        ((hqs l).comp_homeomorph (Homeomorph.addRight y)).comp_left (inner_zero_right _)
      simpa only [G, smul_eq_mul, mul_comm] using
        (hlk l).integrable_smul_left_of_hasCompactSupport hq' hs'
    rw [← integral_finsetSum _ fun l _ => hshift l]
    exact kernel_test hd hv hvc (J i y) y
  have hsecond : (∑ l, ∫ x, W i l l x) = 0 := by
    have horder : (∑ l, ∫ x, W i l l x) = ∑ l, ∫ z, ∫ y, G i l l (y, z) :=
      Finset.sum_congr rfl fun l _ => (htransfer i l l).trans (integral_prod_symm _ (hiG i l l))
    rw [horder]
    rw [← integral_finsetSum _ fun l _ => (hiG i l l).integral_prod_right]
    trans ∫ _ : Point d, (0 : ℝ)
    · congr 1
      funext z
      have hqv : ContDiff ℝ ∞ (fun y => v (y + z)) :=
        hv.comp (contDiff_id.add contDiff_const)
      have hpoint (l : Fin d) :
          Integrable (fun y => G i l l (y, z)) := by
        obtain ⟨A, hA⟩ := (hq l).bounded_above_of_compact_support (hqs l)
        refine (((hiJ l).norm.const_mul A).const_mul ‖k i z‖).mono' ?_ ?_
        · apply Measurable.aestronglyMeasurable
          change Measurable (fun y => k i z * inner ℝ (J l y) (q l (z + y)))
          exact (measurable_const (a := k i z)).mul <|
            (continuous_fst.inner continuous_snd).measurable.comp
              ((hmJ l).prodMk ((hq l).measurable.comp
                ((measurable_const (a := z)).add measurable_id)))
        · filter_upwards with y
          change ‖k i z * inner ℝ (J l y) (q l (z + y))‖ ≤ _
          rw [norm_mul]
          calc
            _ ≤ ‖k i z‖ * (‖J l y‖ * ‖q l (z + y)‖) := by
              gcongr
              exact norm_inner_le_norm _ _
            _ ≤ _ := by rw [mul_comm A]; gcongr; exact hA _
      rw [← integral_finsetSum _ fun l _ => hpoint l]
      simp only [G, ← Finset.mul_sum, integral_const_mul, add_comm z,
        show ∀ l y, q l (y + z) = derivCoord l (fun t => v (t + z)) y from
          fun l y => congrArg (fun A : Point d →L[ℝ] Value m => A (basis l))
            (translate_fderiv (hv.differentiable (by simp)) z y).symm]
      rw [show (∫ y, ∑ l, inner ℝ (J l y) (derivCoord l (fun t => v (t + z)) y)) = 0
        from div_pairing hdiv hd hB hD hN hqv, mul_zero]
    · exact integral_zero _ _
  have hlhs : Integrable (fun x => inner ℝ (fluxRow B i x) (v x)) (bulk Ω) := by
    obtain ⟨A, hA⟩ := hv.continuous.bounded_above_of_compact_support hvc
    apply (integrable_indicator_iff hmD).mp
    refine ((hiJ i).norm.const_mul A).mono' ?_ ?_
    · have hm : Measurable (fun x => inner ℝ (J i x) (v x)) := by
        exact (continuous_fst.inner continuous_snd).measurable.comp
          ((hmJ i).prodMk hv.continuous.measurable)
      convert hm.aestronglyMeasurable using 1
      funext x
      by_cases hx : x ∈ Ω.interior <;> simp [J, extendedRow, hx]
    · filter_upwards with x
      by_cases hx : x ∈ Ω.interior
      · simp only [indicator_of_mem hx, J, extendedRow]
        exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hA x)
          (norm_nonneg _)).trans_eq (mul_comm _ _))
      · simp [J, extendedRow, hx]
  have hR (x : Point d) :
      (∑ l, inner ℝ (bdrySkewPotential Ω B l i x) (q l x)) =
        ∑ l, (W l i l x - W i l l x) := by
    simp only [hS, inner_sub_left, W]
  refine ⟨hlhs, ?_, ?_⟩
  · simp_rw [← show ∀ l, q l = derivCoord l v by intro l; rfl, hR]
    exact integrable_finsetSum _ fun l _ => (hiW l i l).sub (hiW i l l)
  · change (∫ x, inner ℝ (fluxRow B i x) (v x) ∂bulk Ω) =
      -(∫ x, ∑ l, inner ℝ (bdrySkewPotential Ω B l i x) (q l x))
    simp_rw [hR]
    rw [integral_finsetSum (f := fun l x => W l i l x - W i l l x) Finset.univ
      (fun l _ => (hiW l i l).sub (hiW i l l))]
    have hsub (l : Fin d) := integral_sub (hiW l i l) (hiW i l l)
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, hfirst, hsecond, sub_zero, neg_neg, bulk,
      ← integral_indicator hmD]
    congr 1
    funext x
    by_cases hx : x ∈ Ω.interior <;> simp [J, extendedRow, hx]

end BoundaryLayers
