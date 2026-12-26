/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Caccioppoli on a cap. SLN L459–474, L6403–6422 and L8677–8707. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

variable {d m : ℕ}

private theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

private theorem norm_toLp_two {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = normLp 2 μ f := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm, exponent_two]

private theorem integral_inner_two {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem integral_norm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = normLp 2 μ f ^ 2 := by
  have h := real_inner_self_eq_norm_sq (hf.norm.toLp (fun x => ‖f x‖))
  rw [integral_inner_two hf.norm hf.norm, norm_toLp_two] at h
  simpa [Real.inner_apply, pow_two, normLp, lpNorm_norm hf.aestronglyMeasurable] using h

private theorem near_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] {K : Set (Point d)} {f : Point d → F}
    (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) (hf : ContinuousOn f (closure K)) :
    MemLp f 2 (volume.restrict K) := by
  have hcomp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hKb.closure⟩
  obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hf).isBounded.exists_norm_le
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKb.measure_lt_top (μ := volume)⟩
  borelize F
  have hm : AEMeasurable f (volume.restrict K) :=
    aemeasurable_restrict_of_measurable_subtype hK
      (hf.mono subset_closure).domRestrict.measurable
  exact (memLp_top_of_bound hm.aestronglyMeasurable B
    ((ae_restrict_mem hK).mono fun x hx => hB _ ⟨x, subset_closure hx, rfl⟩)).mono_exponent
      (by simp)

private theorem smooth_cutoff :
    ∃ L : ℝ, 0 < L ∧ ∀ (p : Point d) (r : ℝ), 0 < r →
      ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧
        tsupport η ⊆ Metric.ball p r ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ Metric.ball p (r / 2), η =ᶠ[𝓝 x] 1) ∧
        (∀ x, ‖fderiv ℝ η x‖ ≤ L * r⁻¹) := by
  let b : ContDiffBump (0 : Point d) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hbSmooth : ContDiff ℝ ∞ (b : Point d → ℝ) := b.contDiff (n := (⊤ : ℕ∞))
  have hc : Continuous (fderiv ℝ (b : Point d → ℝ)) :=
    hbSmooth.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := ((b.hasCompactSupport.image_of_continuousOn hc.continuousOn).isBounded).exists_norm_le
  let L := max 1 B
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hder (x : Point d) : ‖fderiv ℝ (b : Point d → ℝ) x‖ ≤ L := by
    by_cases hx : x ∈ tsupport (b : Point d → ℝ)
    · exact (hB _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · simp [fderiv_of_notMem_tsupport ℝ hx, hL.le]
  refine ⟨L, hL, fun p r hr => ?_⟩
  let T : Point d →L[ℝ] Point d := r⁻¹ • ContinuousLinearMap.id ℝ _
  let η : Point d → ℝ := fun x => b (T (x - p))
  have hcη : ContDiff ℝ ∞ η := hbSmooth.comp (T.contDiff.comp (contDiff_id.sub contDiff_const))
  have hdist (x : Point d) : dist (T (x - p)) 0 = r⁻¹ * dist x p := by
    simp [T, dist_eq_norm, norm_smul, abs_of_pos hr]
  have hTc : Continuous (fun x : Point d => T (x - p)) :=
    T.continuous.comp (continuous_id.sub continuous_const)
  have hpre : tsupport η ⊆ (fun x => T (x - p)) ⁻¹' tsupport (b : Point d → ℝ) :=
    closure_minimal (fun x hx => subset_tsupport (b : Point d → ℝ) hx)
      ((isClosed_tsupport (b : Point d → ℝ)).preimage hTc)
  refine ⟨η, hcη, fun x hx => ?_, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_, fun x => ?_⟩
  · have hx' := hpre hx
    change T (x - p) ∈ tsupport (b : Point d → ℝ) at hx'
    rw [b.tsupport_eq, Metric.mem_closedBall, hdist] at hx' 
    exact Metric.mem_ball.mpr <| (inv_mul_le_iff₀ hr).mp hx' |>.trans_lt (by
      change r * (3 / 4) < r
      linarith)
  · have hx' : T (x - p) ∈ Metric.ball 0 b.rIn := by
      rw [Metric.mem_ball, hdist, inv_mul_lt_iff₀ hr]
      change dist x p < r * (1 / 2)
      rw [show r * (1 / 2) = r / 2 by ring]
      exact Metric.mem_ball.mp hx
    exact (b.eventuallyEq_one_of_mem_ball hx').comp_tendsto
      hTc.continuousAt
  · have hT : HasFDerivAt (fun y => T (y - p)) T x :=
      T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    rw [show fderiv ℝ η x = (fderiv ℝ (b : Point d → ℝ) (T (x - p))).comp T from
      ((hbSmooth.differentiable (by simp) _).hasFDerivAt.comp x hT).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hder _) ?_
      (norm_nonneg _) hL.le)
    rw [show ‖T‖ = r⁻¹ * ‖ContinuousLinearMap.id ℝ (Point d)‖ by
      simp [T, norm_smul, abs_of_pos hr]]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le)

private theorem coeff_pointwise {K : Set (Point d)} {r M : ℝ} (hM : 0 ≤ M)
    {A : Coeff d m} (hA : ScaledCoeffBound 0 r K M A) {x : Point d} (hx : x ∈ K)
    (w : Vec (Fin d × Fin m)) :
    ‖actOnGradient A (fun _ => w) x‖ ≤ ((d : ℝ) * m) ^ 2 * M * ‖w‖ := by
  have hentry (i : Fin d) (α : Fin m) (j : Fin d) (β : Fin m) :
      ‖A x i j α β * w (j, β)‖ ≤ M * ‖w‖ := by
    have hb : ‖A x i j α β‖ ≤ M := by simpa using hA i j α β 0 (le_refl 0) x hx
    rw [norm_mul]
    exact mul_le_mul hb (PiLp.norm_apply_le w (j, β)) (norm_nonneg _) hM
  let z := actOnGradient A (fun _ => w) x
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  calc
    ‖z‖ = ‖∑ i, z i • b i‖ := congrArg norm (b.sum_repr z).symm
    _ ≤ ∑ i, ‖z i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d × Fin m, ∑ _j : Fin d, ∑ _β : Fin m, M * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one]
      change ‖∑ j, ∑ β, A x i.1 j i.2 β * w (j, β)‖ ≤ _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => hentry _ _ j β))
    _ = _ := by simp [Fintype.card_prod, Nat.cast_mul]; ring

private theorem coeff_coercive {A : Coeff d m} {ell : ℝ}
    (hA : Elliptic ell A) (x : Point d) (w : Vec (Fin d × Fin m)) :
    ell * ‖w‖ ^ 2 ≤ inner ℝ (actOnGradient A (fun _ => w) x) w := by
  have h := (hA.2 x fun i α => w (i, α)).1
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  change ell * (∑ i, ∑ α, w (i, α) ^ 2) ≤
    ∑ i, ∑ α, w (i, α) * (∑ j, ∑ β, A x i j α β * w (j, β))
  simp only [gradientNormSq] at h
  refine h.trans_eq ?_
  unfold energyForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [Finset.mul_sum, mul_assoc]

private theorem rows_inner (F H : Vec (Fin d × Fin m)) :
    inner ℝ F H = ∑ i : Fin d, inner ℝ (vec fun α : Fin m => F (i, α))
      (vec fun α : Fin m => H (i, α)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  rfl

private theorem local_green (hdiv : DomainDivergence.Stmt)
    {Ω : Domain d} {D U : Set (Point d)} {n : Point d → Point d} (hd : 2 ≤ d)
    (hclass : InDomainClass Ω D n) (hD : IsOpen D) (hU : IsOpen U)
    {p : Point d} {r : ℝ} (hcap : closure D ∩ Metric.ball p r ⊆ U)
    (Q : Fin d → Field d m) (f v : Field d m)
    (hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) U) (hv : ContDiffOn ℝ ∞ v U)
    (hs : tsupport v ⊆ Metric.ball p r)
    (heq : EqOn (fun x => -∑ i, derivCoord i (Q i) x) f (D ∩ Metric.ball p r))
    (hb : ∀ x ∈ frontier D ∩ Metric.ball p r,
      inner ℝ (∑ i, n x i • Q i x) (v x) = 0) :
    let g := fun x => (∑ i, inner ℝ (Q i x) (derivCoord i v x)) - inner ℝ (f x) (v x)
    Integrable g (volume.restrict (D ∩ Metric.ball p r)) ∧
      (∫ x in D ∩ Metric.ball p r, g x) = 0 := by
  intro g
  let P : FluxField d 1 := fun x => vec fun i => inner ℝ (Q i.1 x) (v x)
  have hPsupp : tsupport P ⊆ tsupport v :=
    closure_minimal (fun x hx => by
      by_contra h
      have hv0 : v x = 0 := notMem_tsupport_iff_eventuallyEq.mp h |>.eq_of_nhds
      exact hx (by ext i; simp [P, vec, hv0])) (isClosed_tsupport _)
  have hcompact : HasCompactSupport P :=
    (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport _) <|
      hPsupp.trans (hs.trans Metric.ball_subset_closedBall)
  have hPc : SmoothNear (closure D) P := by
    refine ⟨U ∪ (tsupport v)ᶜ, hU.union (isClosed_tsupport v).isOpen_compl, ?_, ?_⟩
    · intro x hx
      by_cases hxv : x ∈ tsupport v
      · exact Or.inl (hcap ⟨hx, hs hxv⟩)
      · exact Or.inr hxv
    · refine ContDiffOn.union_of_isOpen ?_ ?_ hU (isClosed_tsupport v).isOpen_compl
      · exact contDiffOn_euclidean.mpr fun i => (hQ i.1).inner ℝ hv
      · apply (contDiffOn_const (c := (0 : Vec (Fin d × Fin 1)))).congr
        intro x hx
        ext i
        simp [P, vec, (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]
  obtain ⟨hi, hbI, h⟩ := hdiv Ω D n hd hclass P hPc (Or.inr hcompact)
  let pr : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hb0 : ∀ᵐ x ∂domainSurface D, pr (normalFlux n P x) = 0 := by
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier (s := D)).measurableSet] with x hxd
    have hh : pr (normalFlux n P x) = inner ℝ (∑ i, n x i • Q i x) (v x) := by
      simp only [normalFlux, map_sum, sum_inner, real_inner_smul_left, map_smul]
      rfl
    rw [hh]
    by_cases hxr : x ∈ Metric.ball p r
    · exact hb x ⟨hxd, hxr⟩
    · have hv0 : v x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun hx => hxr (hs hx))).eq_of_nhds
      rw [hv0, inner_zero_right]
  have hP0 : (∫ x in D, pr (fluxDiv P x)) = 0 := by
    have ht := congrArg pr h
    rw [← pr.integral_comp_comm hi, ← pr.integral_comp_comm hbI,
      integral_congr_ae hb0, integral_zero] at ht
    exact ht
  have hre : (∫ x in D ∩ Metric.ball p r, pr (fluxDiv P x)) =
      ∫ x in D, pr (fluxDiv P x) := by
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_left ?_
    intro x hx
    have hxs : x ∉ tsupport P := fun hxp => hx.2 ⟨hx.1, hs (hPsupp hxp)⟩
    have hz : P =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxs
    have hz' (i : Fin d) : fluxRow P i =ᶠ[𝓝 x] 0 := by
      filter_upwards [hz] with y hy
      ext α
      change P y (i, α) = 0
      simp [show P y = 0 from hy]
    have hz'' (i : Fin d) : fderiv ℝ (fluxRow P i) x = 0 := by
      rw [(hz' i).fderiv_eq]
      simp
    simp [fluxDiv, derivCoord, hz'']
  rw [← hre] at hP0
  have hI : Integrable (fun x => pr (fluxDiv P x)) (volume.restrict (D ∩ Metric.ball p r)) :=
    (pr.integrable_comp hi).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hag : g =ᵐ[volume.restrict (D ∩ Metric.ball p r)] fun x => pr (fluxDiv P x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (hD.inter Metric.isOpen_ball).measurableSet]
      with x hx
    have hxU := hU.mem_nhds (hcap ⟨subset_closure hx.1, hx.2⟩)
    let inc : ℝ →L[ℝ] Value 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec fun _ => 1)
    have hpv (i : Fin d) : fluxRow P i = inc ∘ fun y => inner ℝ (Q i y) (v y) := by
      funext y
      ext a
      change _ = inner ℝ (Q i y) (v y) * 1
      simp [P, fluxRow, vec]
    have hpr (a : ℝ) : pr (inc a) = a := by
      change a * 1 = a
      ring
    have hder (i : Fin d) : pr (derivCoord i (fluxRow P i) x) =
        inner ℝ (Q i x) (derivCoord i v x) + inner ℝ (derivCoord i (Q i) x) (v x) := by
      have hqi := ((hQ i).contDiffAt hxU).differentiableAt (by simp)
      have hvi := (hv.contDiffAt hxU).differentiableAt (by simp)
      rw [derivCoord, hpv, (inc.hasFDerivAt.comp x ((hqi.inner ℝ hvi).hasFDerivAt)).fderiv]
      change pr (inc (fderiv ℝ (fun y => inner ℝ (Q i y) (v y)) x (basis i))) = _
      rw [hpr, fderiv_inner_apply ℝ hqi hvi]
      rfl
    simp only [fluxDiv, map_sum, hder, Finset.sum_add_distrib, ← sum_inner]
    change _ - inner ℝ (f x) (v x) = _
    rw [← heq hx, inner_neg_left, sub_neg_eq_add]
  exact ⟨hI.congr hag.symm, (integral_congr_ae hag).trans hP0⟩

private def outer (a : Point d →L[ℝ] ℝ) (w : Value m) : Vec (Fin d × Fin m) :=
  vec fun i => a (basis i.1) * w i.2

private theorem outer_norm (a : Point d →L[ℝ] ℝ) (w : Value m) :
    ‖outer a w‖ ≤ (d : ℝ) * m * ‖a‖ * ‖w‖ := by
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  have hb (i : Fin d) : ‖basis i‖ = 1 := by simp [basis]
  calc
    ‖outer a w‖ = ‖∑ i, outer a w i • b i‖ :=
      congrArg norm (b.sum_repr (outer a w)).symm
    _ ≤ ∑ i, ‖outer a w i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d × Fin m, ‖a‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one]
      change ‖a (basis i.1) * w i.2‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (by simpa only [hb, mul_one] using a.le_opNorm (basis i.1))
        (PiLp.norm_apply_le w i.2) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, mul_assoc]

private theorem grad_cutoff {η : Point d → ℝ} {u : Field d m} {x : Point d}
    (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x) (c : Value m) :
    gradVec (fun y => η y ^ 2 • (u y - c)) x =
      η x • (η x • gradVec u x + (2 : ℝ) • outer (fderiv ℝ η x) (u x - c)) := by
  have hd := (hη.hasFDerivAt.pow 2).smul (hu.hasFDerivAt.sub_const c)
  ext ⟨i, α⟩
  change fderiv ℝ ((fun y => η y ^ 2) • (fun y => u y - c)) x (basis i) α =
    η x * (η x * derivCoord i u x α + 2 * (fderiv ℝ η x (basis i) * (u x - c) α))
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    derivCoord]
  ring

private theorem coeff_smul (A : Coeff d m) (x : Point d) (a : ℝ)
    (w : Vec (Fin d × Fin m)) :
    actOnGradient A (fun _ => a • w) x = a • actOnGradient A (fun _ => w) x := by
  ext ⟨i, α⟩
  simp only [actOnGradient, vec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

private theorem young_quarter {ell : ℝ} (he : 0 < ell) (s t : ℝ) :
    s * t ≤ ell / 4 * s ^ 2 + ell⁻¹ * t ^ 2 := by
  apply le_of_mul_le_mul_left (a := ell) _ he
  have hi : ell * ell⁻¹ = 1 := mul_inv_cancel₀ he.ne'
  calc
    ell * (s * t) ≤ ell * (ell / 4) * s ^ 2 + t ^ 2 := by
      nlinarith only [sq_nonneg (ell * s / 2 - t)]
    _ = ell * (ell / 4 * s ^ 2 + ell⁻¹ * t ^ 2) := by
      rw [mul_add, ← mul_assoc ell ell⁻¹, hi, one_mul, mul_assoc]

private theorem cutoff_energy_pointwise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ell B : ℝ} (he : 0 < ell)
    (X Y Z P : E) (F : ℝ)
    (hc : ell * ‖X‖ ^ 2 ≤ inner ℝ P X) (hp : ‖P‖ ≤ B * ‖X‖) :
    (ell / 2) * ‖X‖ ^ 2 ≤
      (inner ℝ (P - Z) (X + Y) - F) +
        (ell⁻¹ * B ^ 2 + 1 / 2) * ‖Y‖ ^ 2 + (ell⁻¹ + 1 / 2) * ‖Z‖ ^ 2 + F := by
  have hcross : -inner ℝ P Y ≤ ‖X‖ * (B * ‖Y‖) := by
    rw [← inner_neg_left]
    calc
      inner ℝ (-P) Y ≤ ‖-P‖ * ‖Y‖ := real_inner_le_norm _ _
      _ ≤ (B * ‖X‖) * ‖Y‖ := by
        simpa only [norm_neg] using mul_le_mul_of_nonneg_right hp (norm_nonneg Y)
      _ = _ := by ring
  have hcross' : -inner ℝ P Y ≤ ell / 4 * ‖X‖ ^ 2 + ell⁻¹ * (B * ‖Y‖) ^ 2 :=
    hcross.trans (young_quarter he _ _)
  have hz : inner ℝ Z X ≤ ell / 4 * ‖X‖ ^ 2 + ell⁻¹ * ‖Z‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact young_quarter he _ _
  have hzy : inner ℝ Z Y ≤ ‖Z‖ ^ 2 / 2 + ‖Y‖ ^ 2 / 2 :=
    (real_inner_le_norm _ _).trans (by nlinarith only [sq_nonneg (‖Z‖ - ‖Y‖)])
  rw [inner_sub_left, inner_add_right, inner_add_right]
  linear_combination hc + hcross' + hz + hzy

private theorem force_rescale {r a b : ℝ} (hr : 0 < r) :
    a * b ≤ (r * a) ^ 2 / 2 + (r⁻¹ * b) ^ 2 / 2 := by
  have heq : (r * a) * (r⁻¹ * b) = a * b := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hr.ne', one_mul]
  nlinarith only [heq, sq_nonneg (r * a - r⁻¹ * b)]

private theorem integrated_cutoff_bound {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X}
    {x g : X → E} {a b : X → F} {e : X → ℝ} {ell C : ℝ}
    (hell : 0 < ell) (hC : 0 < C) (hx : MemLp x 2 μ) (hg : MemLp g 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (he : Integrable e μ)
    (he0 : (∫ y, e y ∂μ) = 0)
    (hbound : ∀ᵐ y ∂μ, (ell / 2) * ‖x y‖ ^ 2 ≤
      e y + C * (‖a y‖ ^ 2 + ‖b y‖ ^ 2 + ‖g y‖ ^ 2)) :
    normLp 2 μ x ≤ Real.sqrt (2 * C / ell) *
      (normLp 2 μ a + normLp 2 μ b + normLp 2 μ g) := by
  have hai := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hbi := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hab : Integrable (fun y => ‖a y‖ ^ 2 + ‖b y‖ ^ 2) μ := hai.add hbi
  have hci : Integrable (fun y => C * (‖a y‖ ^ 2 + ‖b y‖ ^ 2 + ‖g y‖ ^ 2)) μ :=
    (hab.add hgi).const_mul C
  have hL := integral_mono_ae
    (((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx).const_mul (ell / 2))
    (he.add hci) hbound
  simp only [Pi.add_apply] at hL
  rw [integral_const_mul, integral_add he hci, integral_const_mul, integral_add hab hgi,
    integral_add hai hbi, he0, zero_add, integral_norm_sq hx, integral_norm_sq ha,
    integral_norm_sq hb, integral_norm_sq hg] at hL
  let s := normLp 2 μ a + normLp 2 μ b + normLp 2 μ g
  have ha0 : 0 ≤ normLp 2 μ a := lpNorm_nonneg
  have hb0 : 0 ≤ normLp 2 μ b := lpNorm_nonneg
  have hg0 : 0 ≤ normLp 2 μ g := lpNorm_nonneg
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hh : normLp 2 μ a ^ 2 + normLp 2 μ b ^ 2 + normLp 2 μ g ^ 2 ≤ s ^ 2 := by
    dsimp [s]
    nlinarith only [mul_nonneg ha0 hb0, mul_nonneg ha0 hg0, mul_nonneg hb0 hg0]
  have hL' := hL.trans (mul_le_mul_of_nonneg_left hh hC.le)
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs0)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  change normLp 2 μ x ^ 2 ≤ (2 * C / ell) * s ^ 2
  rw [show (2 * C / ell) * s ^ 2 = (C * s ^ 2) / (ell / 2) by
    field_simp]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hL')

/-- SLN L459–474 and L6403–6422. The localized divergence identity
uses the matched conormal on the true face of the cap. -/
public theorem PatchCaccioppoli.of_inputs
    (hdiv : DomainDivergence.Stmt) :
    PatchCaccioppoli.Stmt := by
  intro d m ell M hd hell hM
  obtain ⟨L, hL, hcut⟩ := smooth_cutoff (d := d)
  let B : ℝ := ((d : ℝ) * m) ^ 2 * M
  let Kη : ℝ := 2 * ((d : ℝ) * m) * L
  let C : ℝ := 1 + (ell⁻¹ * B ^ 2 + 1 / 2) * Kη ^ 2 + ell⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  let Cnat := ⌈Real.sqrt (2 * C / ell)⌉₊ + 1
  have hCnat : Real.sqrt (2 * C / ell) ≤ (Cnat : ℝ) :=
    (Nat.le_ceil _).trans (by simp [Cnat])
  refine ⟨Cnat, Nat.succ_pos _, ?_⟩
  intro Ω D n hclass bc p r A f u G hr hA hAs hAb hu hf hG hP hbc c hc
  obtain ⟨η, hη, hηsupp, hη01, hη1, hηd⟩ := hcut p r hr
  let K := D ∩ Metric.ball p r
  let μ := volume.restrict K
  have hD := (DomainClassBasic.proof Ω D n hd hclass).1
  have hKm : MeasurableSet K := (hD.inter Metric.isOpen_ball).measurableSet
  have hKb : Bornology.IsBounded K := Metric.isBounded_ball.subset inter_subset_right
  let w : Field d m := fun x => u x - c
  let v : Field d m := fun x => η x ^ 2 • w x
  let W := gradVec u
  let X : FluxField d m := fun x => η x • W x
  let Y : FluxField d m := fun x => (2 : ℝ) • outer (fderiv ℝ η x) (w x)
  let Z : FluxField d m := fun x => η x • G x
  let Q : Fin d → Field d m := fun i x => flux A u i x - fluxRow G i x
  obtain ⟨Uu, hUu, huU, hsu⟩ := hu
  obtain ⟨Uf, _, hfU, hsf⟩ := hf
  obtain ⟨Ug, hUg, hGU, hsG⟩ := hG
  choose Ua hUa haU hsA using hAs
  let U := Uu ∩ Ug ∩ ⋂ i, ⋂ j, ⋂ α, ⋂ β, Ua i j α β
  have hU : IsOpen U := (hUu.inter hUg).inter <|
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => hUa i j α β
  have hcap : closure D ∩ Metric.ball p r ⊆ U := by
    intro x hx
    have hx' := Metric.isOpen_ball.closure_inter hx
    refine ⟨⟨huU hx', hGU hx'⟩, ?_⟩
    simp only [mem_iInter]
    exact fun i j α β => haU i j α β hx
  have hud (i : Fin d) : ContDiffOn ℝ ∞ (derivCoord i u) Uu :=
    (hsu.fderiv_of_isOpen hUu (by simp)).clm_apply contDiffOn_const
  have hWc : ContinuousOn W Uu :=
    (contDiffOn_euclidean.mpr (fun i => (contDiffOn_euclidean.mp (hud i.1)) i.2) :
      ContDiffOn ℝ ∞ (gradVec u) Uu).continuousOn
  have hflux (i : Fin d) : ContDiffOn ℝ ∞ (flux A u i) U := by
    apply contDiffOn_euclidean.mpr
    intro α
    change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β) U
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
      ((hsA i j α β).mono fun _ hx =>
        mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx.2 i) j) α) β).mul
        (((contDiffOn_euclidean.mp (hud j)) β).mono (inter_subset_left.trans inter_subset_left))
  have hrow (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow G i) U :=
    contDiffOn_euclidean.mpr fun α =>
      ((contDiffOn_euclidean.mp hsG) (i, α)).mono (inter_subset_left.trans inter_subset_right)
  have hQ (i : Fin d) : ContDiffOn ℝ ∞ (Q i) U := (hflux i).sub (hrow i)
  have hv : ContDiffOn ℝ ∞ v U :=
    (hη.pow 2).contDiffOn.smul ((hsu.mono (inter_subset_left.trans inter_subset_left)).sub
      contDiffOn_const)
  have hvs : tsupport v ⊆ Metric.ball p r := by
    refine (closure_minimal (t := tsupport η) (fun x hx => ?_) (isClosed_tsupport η)).trans hηsupp
    by_contra hn
    have hη0 : η x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds
    exact hx (by simp [v, hη0])
  have hsource : EqOn (fun x => -∑ i, derivCoord i (Q i) x) f K := by
    intro x hx
    have hxU := hU.mem_nhds (hcap ⟨subset_closure hx.1, hx.2⟩)
    have hds (i : Fin d) : derivCoord i (Q i) x =
        derivCoord i (flux A u i) x - derivCoord i (fluxRow G i) x := by
      change fderiv ℝ (flux A u i - fluxRow G i) x (basis i) = _
      rw [fderiv_sub (((hflux i).contDiffAt hxU).differentiableAt (by simp))
        (((hrow i).contDiffAt hxU).differentiableAt (by simp))]
      rfl
    simp only [hds, Finset.sum_sub_distrib, neg_sub]
    change fluxDiv G x - (∑ i, derivCoord i (flux A u i) x) = f x
    have he := hP hx
    unfold ellipticOp at he
    abel_nf at he ⊢
    rw [he]
    abel
  have hboundary : ∀ x ∈ frontier D ∩ Metric.ball p r,
      inner ℝ (∑ i, n x i • Q i x) (v x) = 0 := by
    intro x hx
    cases bc with
    | dirichlet =>
      have hu0 : u x = 0 := hbc hx
      have hc0 := hc rfl
      simp [v, w, hu0, hc0]
    | conormal =>
      have he : conormal A (n x) u x = normalFlux n G x := hbc x hx
      simp only [Q, smul_sub, Finset.sum_sub_distrib]
      change inner ℝ (conormal A (n x) u x - normalFlux n G x) (v x) = 0
      rw [he, sub_self, inner_zero_left]
  obtain ⟨hres, hres0⟩ := local_green hdiv hd hclass hD hU hcap Q f v hQ hv hvs
    hsource hboundary
  have hw : MemLp w 2 μ := near_memLp hKm hKb ((hsu.continuousOn.mono huU).sub continuousOn_const)
  have hf2 : MemLp f 2 μ := near_memLp hKm hKb (hsf.continuousOn.mono hfU)
  have hg2 : MemLp G 2 μ := near_memLp hKm hKb (hsG.continuousOn.mono hGU)
  have hW : MemLp W 2 μ := near_memLp hKm hKb (hWc.mono huU)
  have hX : MemLp X 2 μ :=
    near_memLp hKm hKb (hη.continuous.continuousOn.smul (hWc.mono huU))
  let a : Field d m := r⁻¹ • w
  let b : Field d m := r • f
  have ha : MemLp a 2 μ := hw.const_smul _
  have hb : MemLp b 2 μ := hf2.const_smul _
  have hxnorm := integrated_cutoff_bound hell hC hX hg2 ha hb hres hres0 (by
    filter_upwards [ae_restrict_mem (μ := volume) hKm] with x hx
    have hgrad : gradVec v x = η x • (X x + Y x) :=
      grad_cutoff (hη.differentiable (by simp) x)
        ((hsu.contDiffAt (hUu.mem_nhds (huU (subset_closure hx)))).differentiableAt (by simp)) c
    let P := actOnGradient A X x
    have hpair : (∑ i, inner ℝ (Q i x) (derivCoord i v x)) =
        inner ℝ (P - Z x) (X x + Y x) := by
      calc
        _ = inner ℝ (actOnGradient A W x - G x) (gradVec v x) := by
          rw [rows_inner]
          rfl
        _ = _ := by
          rw [hgrad, real_inner_smul_right, ← real_inner_smul_left, smul_sub]
          change inner ℝ (η x • actOnGradient A W x - Z x) (X x + Y x) = _
          rw [show η x • actOnGradient A W x = P from (coeff_smul A x (η x) (W x)).symm]
    have hnorm := cutoff_energy_pointwise hell (X x) (Y x) (Z x) P (inner ℝ (f x) (v x))
      (coeff_coercive hA x (X x)) (coeff_pointwise hM hAb hx (X x))
    rw [← hpair] at hnorm
    refine hnorm.trans ?_
    have hYa : ‖Y x‖ ≤ Kη * ‖a x‖ := by
      rw [show ‖Y x‖ = 2 * ‖outer (fderiv ℝ η x) (w x)‖ by simp [Y, norm_smul]]
      have h0 : 0 ≤ (d : ℝ) * m := by positivity
      calc
        _ ≤ 2 * ((d : ℝ) * m * ‖fderiv ℝ η x‖ * ‖w x‖) :=
          mul_le_mul_of_nonneg_left (outer_norm _ _) (by norm_num)
        _ ≤ 2 * ((d : ℝ) * m * (L * r⁻¹) * ‖w x‖) := by gcongr; exact hηd x
        _ = _ := by
          simp only [a, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, Kη]
          ring
    have hZg : ‖Z x‖ ≤ ‖G x‖ := by
      rw [show ‖Z x‖ = η x * ‖G x‖ by simp [Z, norm_smul, abs_of_nonneg (hη01 x).1]]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
    have hvw : ‖v x‖ ≤ ‖w x‖ := by
      have hη2 : η x ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ (hη01 x).1 zero_le_one).2 (hη01 x).2
      rw [show ‖v x‖ = η x ^ 2 * ‖w x‖ by
        simp [v, norm_smul]]
      exact mul_le_of_le_one_left (norm_nonneg _) hη2
    have hf' : inner ℝ (f x) (v x) ≤ ‖b x‖ ^ 2 / 2 + ‖a x‖ ^ 2 / 2 := by
      refine ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hvw (norm_nonneg _))).trans ?_
      simpa only [a, b, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
        using force_rescale (a := ‖f x‖) (b := ‖w x‖) hr
    have hYa' := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by dsimp [Kη]; positivity)).mpr hYa)
      (show 0 ≤ ell⁻¹ * B ^ 2 + 1 / 2 by positivity)
    have hZg' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hZg)
      (show 0 ≤ ell⁻¹ + 1 / 2 by positivity)
    have hc₁ : (ell⁻¹ * B ^ 2 + 1 / 2) * Kη ^ 2 + 1 / 2 ≤ C := by
      dsimp [C]; linarith [inv_nonneg.mpr hell.le]
    have hc₂ : ell⁻¹ + 1 / 2 ≤ C := by
      dsimp [C]
      have hpos : 0 ≤ (ell⁻¹ * B ^ 2 + 1 / 2) * Kη ^ 2 := by positivity
      linarith
    have hc₃ : (1 / 2 : ℝ) ≤ C := (show (1 / 2 : ℝ) ≤ ell⁻¹ + 1 / 2 by linarith [inv_nonneg.mpr hell.le]).trans hc₂
    have h₁ := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg ‖a x‖)
    have h₂ := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg ‖G x‖)
    have h₃ := mul_le_mul_of_nonneg_right hc₃ (sq_nonneg ‖b x‖)
    linear_combination hYa' + hZg' + hf' + h₁ + h₂ + h₃)
  have hsmall : D ∩ Metric.ball p (r / 2) ⊆ K :=
    inter_subset_inter_right D (Metric.ball_subset_ball (by linarith))
  have hμsmall := Measure.restrict_mono (μ := volume) hsmall le_rfl
  refine ⟨hw, hf2, hg2, ?_, ?_⟩
  · rw [exponent_two]
    exact hW.mono_measure hμsmall
  · have heq : W =ᵐ[volume.restrict (D ∩ Metric.ball p (r / 2))] X := by
      filter_upwards [ae_restrict_mem (μ := volume) (hD.inter Metric.isOpen_ball).measurableSet]
        with x hx
      have hηx : η x = 1 := (hη1 x hx.2).eq_of_nhds
      simp [X, hηx]
    have hinner : normLp 2 (volume.restrict (D ∩ Metric.ball p (r / 2))) W ≤ normLp 2 μ X := by
      simp only [normLp, exponent_two, ← toReal_eLpNorm, eLpNorm_congr_ae heq]
      exact ENNReal.toReal_mono hX.eLpNorm_ne_top (eLpNorm_mono_measure _ hμsmall)
    refine hinner.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hCnat (by
      have h₁ : 0 ≤ normLp 2 μ w := lpNorm_nonneg
      have h₂ : 0 ≤ normLp 2 μ f := lpNorm_nonneg
      have h₃ : 0 ≤ normLp 2 μ G := lpNorm_nonneg
      positivity)))
    simpa only [a, b, normLp, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr] using hxnorm

end BoundaryLayers
