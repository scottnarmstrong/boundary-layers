/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherResidual
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Natural-flux testing and the last term of SZ16 L3658–3684. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers.HigherEnergy

variable {d m : ℕ}

public theorem domain_open (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hD, _⟩ := Ω.definingFunction
  rw [hD]
  exact isOpen_lt hρ.continuous continuous_const

public theorem reference (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  left
  refine ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · intro x _
    simp

public theorem compact_closure (Ω : Domain d) : IsCompact (closure Ω.interior) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, Ω.bounded.closure⟩

public theorem bulk_finite (Ω : Domain d) : IsFiniteMeasure (bulk Ω) :=
  ⟨by simpa [bulk] using Ω.bounded.measure_lt_top (μ := volume)⟩

public theorem near_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {p : ℝ≥0∞} (Ω : Domain d)
    (hf : SmoothNear (closure Ω.interior) f) : MemLp f p (bulk Ω) := by
  have := bulk_finite Ω
  obtain ⟨U, _, hU, hs⟩ := hf
  have hc := hs.continuousOn.mono hU
  obtain ⟨B, hB⟩ := (compact_closure Ω).exists_bound_of_continuousOn hc
  have hD := (domain_open Ω).measurableSet
  exact MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable hD) B ((ae_restrict_mem hD).mono fun x hx => hB x (subset_closure hx))

public theorem coord_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} (hU : IsOpen U) {f : Point d → E}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin d) : ContDiffOn ℝ ∞ (derivCoord i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

public theorem diff_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} (hU : IsOpen U) {f : Point d → E} (hf : ContDiffOn ℝ ∞ f U)
    {x : Point d} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

public theorem coord_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {x : Point d} (hf : DifferentiableAt ℝ f x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (i : Fin d) :
    derivCoord i (fun y => L (f y)) x = L (derivCoord i f x) := by
  exact congrArg (fun D : Point d →L[ℝ] F => D (basis i))
    (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

public theorem coord_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Point d → E} {x : Point d} (hf : ∀ i, DifferentiableAt ℝ (f i) x) (j : Fin d) :
    derivCoord j (fun y => ∑ i, f i y) x = ∑ i, derivCoord j (f i) x := by
  have hfun : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    simp [Finset.sum_apply]
  rw [hfun, derivCoord]
  rw [fderiv_sum (fun i _ => hf i), sum_apply]
  rfl

public theorem coord_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} (hU : IsOpen U) {f : Point d → E} (hf : ContDiffOn ℝ ∞ f U)
    {x : Point d} (hx : x ∈ U) (i j : Fin d) :
    derivCoord i (derivCoord j f) x = derivCoord j (derivCoord i f) x := by
  have hs := hf.contDiffAt (hU.mem_nhds hx)
  have hfd := diff_at hU (hf.fderiv_of_isOpen hU (by simp)) hx
  have he (k l : Fin d) : derivCoord k (derivCoord l f) x =
      fderiv ℝ (fderiv ℝ f) x (basis k) (basis l) :=
    coord_proj hfd (ContinuousLinearMap.apply ℝ E (basis l)) k
  rw [he, he]
  exact hs.isSymmSndFDerivAt (by simp) _ _

public theorem periodic_bound {ι : Type*} [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ι → Point d → E) (hf : ∀ i, TorusSmooth (f i)) (k : ℕ) :
    ∃ B > 0, ∀ i w, w.length ≤ k → ∀ x, ‖cellDerivs w (f i) x‖ ≤ B := by
  choose B _ hB using fun i => (TorusSmoothData.proof d (f i) (hf i)).2 k
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun i w hw x => (hB i w hw x).trans ((hM (mem_range_self i)).trans (le_max_left _ _))⟩

public theorem scalar_divergence (Ω : Domain d) (hd : 2 ≤ d)
    {U : Set (Point d)} (hU : IsOpen U) (hDU : closure Ω.interior ⊆ U)
    (P : Fin d → Point d → ℝ) (hP : ∀ i, ContDiffOn ℝ ∞ (P i) U) :
    (∫ x, (∑ i, derivCoord i (P i) x) ∂bulk Ω) =
      ∫ x, (∑ i, Ω.normal x i * P i x) ∂surface Ω := by
  let Q : FluxField d 1 := fun x => vec fun i => P i.1 x
  have hQ : SmoothNear (closure Ω.interior) Q :=
    ⟨U, hU, hDU, contDiffOn_euclidean.mpr fun i => hP i.1⟩
  obtain ⟨hdiv, hnormal, heq⟩ :=
    DomainDivergence.proof Ω Ω.interior Ω.normal hd (reference Ω) Q hQ (Or.inl Ω.bounded)
  let L : Value 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have e := congrArg L heq
  rw [← L.integral_comp_comm hdiv, ← L.integral_comp_comm hnormal] at e
  refine Eq.trans (integral_congr_ae ?_) (e.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet] with x hx
    simp only [fluxDiv, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ContDiffOn ℝ ∞ (fluxRow Q i) U :=
      contDiffOn_euclidean.mpr fun _ => hP i
    exact coord_proj (diff_at hU hi (hDU (subset_closure hx))) L i
  · apply Filter.Eventually.of_forall
    intro x
    simp only [normalFlux, map_sum, map_smul, smul_eq_mul]
    rfl

public theorem flux_pairing (Ω : Domain d) (hd : 2 ≤ d) {G : FluxField d m} {v : Field d m}
    (hG : SmoothNear (closure Ω.interior) G) (hv : SmoothNear (closure Ω.interior) v) :
    (∫ x, inner ℝ (G x) (gradVec v x) ∂bulk Ω) =
      (∫ x, inner ℝ ((-fluxDiv G) x) (v x) ∂bulk Ω) +
        ∫ x, inner ℝ (normalFlux Ω.normal G x) (v x) ∂surface Ω := by
  obtain ⟨U, hU, hDU, hG⟩ := hG
  obtain ⟨V, hV, hDV, hv⟩ := hv
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hDW : closure Ω.interior ⊆ W := subset_inter hDU hDV
  have hv' := hv.mono (show W ⊆ V from inter_subset_right)
  have hrow (i : Fin d) : ContDiffOn ℝ ∞ (fluxRow G i) W :=
    contDiffOn_euclidean.mpr fun α => (contDiffOn_euclidean.mp (hG.mono inter_subset_left)) (i, α)
  let p (i : Fin d) (x : Point d) := inner ℝ (fluxRow G i x) (v x)
  have heq := scalar_divergence Ω hd hW hDW p (fun i => (hrow i).inner ℝ hv')
  let a := fun x => inner ℝ (G x) (gradVec v x)
  let b := fun x => inner ℝ (fluxDiv G x) (v x)
  have ha : SmoothNear (closure Ω.interior) a :=
    ⟨W, hW, hDW, (hG.mono inter_subset_left).inner ℝ
      (contDiffOn_euclidean.mpr fun i => (contDiffOn_euclidean.mp (coord_deriv hW hv' i.1)) i.2)⟩
  have hb : SmoothNear (closure Ω.interior) b :=
    ⟨W, hW, hDW, (ContDiffOn.sum fun i _ => coord_deriv hW (hrow i) i).inner ℝ hv'⟩
  have hdiv : (∫ x, (∑ i, derivCoord i (p i) x) ∂bulk Ω) =
      ∫ x, a x + b x ∂bulk Ω := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet] with x hx
    have hxW := hDW (subset_closure hx)
    have hp (i : Fin d) : derivCoord i (p i) x =
        inner ℝ (fluxRow G i x) (derivCoord i v x) +
          inner ℝ (derivCoord i (fluxRow G i) x) (v x) :=
      fderiv_inner_apply ℝ (diff_at hW (hrow i) hxW) (diff_at hW hv' hxW) (basis i)
    simp_rw [hp]
    rw [Finset.sum_add_distrib]
    simp only [a, b, fluxDiv, sum_inner, PiLp.inner_apply, Fintype.sum_prod_type]
    rfl
  rw [hdiv, integral_add (memLp_one_iff_integrable.mp (near_mem Ω ha))
    (memLp_one_iff_integrable.mp (near_mem Ω hb))] at heq
  have hn : (fun x => ∑ i, Ω.normal x i * p i x) =
      fun x => inner ℝ (normalFlux Ω.normal G x) (v x) := by
    funext x
    simp [normalFlux, p, sum_inner, real_inner_smul_left]
  rw [hn] at heq
  simp only [Pi.neg_apply, inner_neg_left, integral_neg]
  dsimp [a, b] at heq
  linarith

public theorem norm_toLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {f : Point d → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = normLp 2 μ f := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm]
  congr 2
  norm_num [exponent]

public theorem inner_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  have h : (fun x => inner ℝ (hf.toLp f x) (hg.toLp g x)) =ᵐ[μ]
      fun x => inner ℝ (f x) (g x) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr h,
    (L2.inner_def _ _).trans (integral_congr_ae h)⟩

public theorem pairing_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {f g : Point d → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, inner ℝ (f x) (g x) ∂μ) ≤ normLp 2 μ f * normLp 2 μ g := by
  rw [← (inner_toLp hf hg).2, ← norm_toLp hf, ← norm_toLp hg]
  exact real_inner_le_norm _ _

public theorem oscillating_smooth {A : Coeff d m} (hA : SmoothCoefficients A) (ε : ℝ)
    (S : Set (Point d)) : SmoothCoeffNear S (oscillating A ε) := by
  intro i j α β
  have hs : ContDiff ℝ ∞ (fun x : Point d => ε⁻¹ • x) := contDiff_const_smul ε⁻¹
  exact ⟨univ, isOpen_univ, subset_univ _, ((hA.2 i j α β).comp hs).contDiffOn⟩

private theorem gradient_energy (A : Coeff d m) {ell : ℝ} (hA : Elliptic ell A)
    (x : Point d) (W : FluxField d m) :
    ell * inner ℝ (W x) (W x) ≤ gradientPair A W W x := by
  have hnorm : gradientNormSq (fun i α => W x (i, α)) = inner ℝ (W x) (W x) := by
    simp only [gradientNormSq, PiLp.inner_apply, Fintype.sum_prod_type, Real.inner_apply, pow_two]
  have hform : energyForm A x (fun i α => W x (i, α)) = gradientPair A W W x := by
    simp only [gradientPair, energyForm, actOnGradient, PiLp.inner_apply, Fintype.sum_prod_type,
      Real.inner_apply, vec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro β _
    ring
  rw [← hnorm, ← hform]
  exact (hA.2 x _).1

public theorem natural_energy (Ω : Domain d) (hd : 2 ≤ d) {A : Coeff d m} {ell : ℝ}
    (hA : Elliptic ell A) (hAs : SmoothCoeffNear (closure Ω.interior) A)
    {G : FluxField d m} {v : Field d m} (hG : SmoothNear (closure Ω.interior) G)
    (hv : RateNaturalNeumann Ω A G v) (hg : MemLp (gradVec v) 2 (bulk Ω)) :
    ell * normLp 2 (bulk Ω) (gradVec v) ^ 2 ≤
      ∫ x, inner ℝ (G x) (gradVec v x) ∂bulk Ω := by
  obtain ⟨hint, _, _, heq⟩ :=
    DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω) A v v hAs hv.1 hv.1 (Or.inl Ω.bounded)
  have h := integral_mono ((inner_toLp hg hg).1.const_mul ell) hint (fun x => gradient_energy A hA x _)
  rw [integral_const_mul, ← (inner_toLp hg hg).2, real_inner_self_eq_norm_sq, norm_toLp hg] at h
  refine h.trans_eq (heq.trans ?_)
  rw [flux_pairing Ω hd hG hv.1]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet] with x hx
    rw [hv.2.1 hx]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier (s := Ω.interior)).measurableSet] with x hx
    rw [hv.2.2.1 x hx]

public theorem natural_bound (Ω : Domain d) (hd : 2 ≤ d) {ell : ℝ} (he : 0 < ell) :
    ∃ K > 0, ∀ {A : Coeff d m}, Elliptic ell A → SmoothCoeffNear (closure Ω.interior) A →
      ∀ {G : FluxField d m} {v : Field d m} {B : ℝ}, 0 ≤ B →
      SmoothNear (closure Ω.interior) G → RateNaturalNeumann Ω A G v →
      ((∫ x, inner ℝ (G x) (gradVec v x) ∂bulk Ω) ≤ B * normLp 2 (bulk Ω) (gradVec v)) →
      LpBound 2 (bulk Ω) v (K * B) := by
  obtain ⟨P, hP, hp⟩ := ConvexMeanPoincare.proof hd
  let L := Metric.diam Ω.interior + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨P * L / ell, by positivity, ?_⟩
  intro A hA hAs G v B hB hG hv heq
  obtain ⟨_, hg, hvnorm⟩ := hp Ω.interior L (domain_open Ω) Ω.nonempty Ω.convex hL
    (fun x hx y hy => (Metric.dist_le_diam_of_mem Ω.bounded hx hy).trans (by simp [L])) v hv.1
  have hm : volumeMean Ω.interior v = 0 := by simp [volumeMean, show (∫ x in Ω.interior, v x) = 0 from hv.2.2.2.2]
  simp only [hm, sub_zero] at hvnorm
  refine ⟨hvnorm.1, hvnorm.2.trans ?_⟩
  let z := normLp 2 (bulk Ω) (gradVec v)
  have hz : 0 ≤ z := lpNorm_nonneg
  have hzB : z ≤ B / ell := by
    by_cases hzero : z = 0
    · rw [hzero]
      positivity
    · apply (le_div_iff₀ hA.1).2
      apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hz (Ne.symm hzero))
      convert (natural_energy Ω hd hA hAs hG hv hg).trans heq using 1; ring
  calc
    P * L * z ≤ P * L * (B / ell) := by gcongr
    _ = P * L / ell * B := by ring

public theorem euclidean_bound {ι : Type*} [Fintype ι] (v : Vec ι) {B : ℝ}
    (h : ∀ i, ‖v i‖ ≤ B) : ‖v‖ ≤ Fintype.card ι * B := by
  let b := EuclideanSpace.basisFun ι ℝ
  have hv : (∑ i, v i • b i) = v := b.sum_repr v
  calc
    ‖v‖ = ‖∑ i, v i • b i‖ := congrArg norm hv.symm
    _ ≤ ∑ i, ‖v i • b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ := by simp [norm_smul]
    _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

public theorem sum_bound {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (f : ι → E) {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) : ‖∑ i, f i‖ ≤ Fintype.card ι * B := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (norm_sum_le_of_le Finset.univ (f := f) fun i _ => h i)

public theorem smooth_grad {S : Set (Point d)} {v : Field d m} (h : SmoothNear S v) :
    SmoothNear S (gradVec v) := by
  obtain ⟨U, hU, hSU, hv⟩ := h
  exact ⟨U, hU, hSU, contDiffOn_euclidean.mpr fun a =>
    (contDiffOn_euclidean.mp (coord_deriv hU hv a.1)) a.2⟩

public theorem lp_two_bound {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} [IsFiniteMeasure μ] {f : Point d → E} (hf : MemLp f 2 μ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    normLp 2 μ f ≤ B * Real.sqrt (μ.real univ) := by
  have hb : MemLp (fun _ : Point d => B) 2 μ := memLp_const _
  have hle := eLpNorm_mono_ae_real (p := 2) hf.aestronglyMeasurable h
  rw [normLp, show exponent 2 = 2 by norm_num [exponent], ← toReal_eLpNorm]
  calc
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm (fun _ : Point d => B) 2 μ).toReal :=
      ENNReal.toReal_mono hb.eLpNorm_ne_top hle
    _ = _ := by
      rw [toReal_eLpNorm, lpNorm_const' (by norm_num) (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
      simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hB]

private def directions : (w : List (Fin d)) → Fin w.length → Point d
  | [] => Fin.elim0
  | i :: w => Fin.cons (basis i) (directions w)

private theorem cell_derivs_iterated {U : Set (Point d)} (hU : IsOpen U)
    {u : Field d m} (hu : ContDiffOn ℝ ∞ u U) (w : List (Fin d)) {x : Point d} (hx : x ∈ U) :
    cellDerivs w u x = iteratedFDeriv ℝ w.length u x (directions w) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    have heq : cellDerivs w u =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ w.length u y (directions w) :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => ih hy
    have hd := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := w.length) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    rw [cellDerivs, derivCoord, heq.fderiv_eq (𝕜 := ℝ)]
    simpa [directions] using
      (hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons (basis i) (directions w))).symm

private theorem directions_norm (w : List (Fin d)) (j : Fin w.length) :
    ‖directions w j‖ = 1 := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons i w ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [directions, basis, PiLp.norm_single]
    · simpa [directions] using ih j

public theorem slow_nonneg (Ω : Domain d) (k : ℕ) (u : Field d m) : 0 ≤ smoothWInfty Ω k u :=
  Finset.sum_nonneg fun _ _ => lpNorm_nonneg

public theorem slow_bound (Ω : Domain d) (k : ℕ) {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) :
    ∀ᵐ x ∂bulk Ω, ∀ w : List (Fin d), w.length ≤ k → ‖cellDerivs w u x‖ ≤ smoothWInfty Ω k u := by
  obtain ⟨U, hU, hDU, hu⟩ := hu
  have hcont (r : ℕ) : ContinuousOn (iteratedFDeriv ℝ r u) (closure Ω.interior) := by
    apply ContinuousOn.mono _ hDU
    refine (hu.continuousOn_iteratedFDerivWithin (m := r) (by simp) hU.uniqueDiffOn).congr ?_
    intro x hx
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hu.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) hx).symm
  have := bulk_finite Ω
  have hmem (r : ℕ) : MemLp (iteratedFDeriv ℝ r u) ⊤ (bulk Ω) := by
    obtain ⟨B, hB⟩ := (compact_closure Ω).exists_bound_of_continuousOn (hcont r)
    have hD := (domain_open Ω).measurableSet
    exact MemLp.of_bound ((hcont r).mono subset_closure |>.aestronglyMeasurable hD) B
      ((ae_restrict_mem hD).mono fun x hx => hB x (subset_closure hx))
  filter_upwards [ae_restrict_mem (domain_open Ω).measurableSet,
    ae_all_iff.mpr fun r => ae_le_lpNorm_exponent_top (hmem r)] with x hx hb
  intro w hw
  rw [cell_derivs_iterated hU hu w (hDU (subset_closure hx))]
  calc
    ‖iteratedFDeriv ℝ w.length u x (directions w)‖ ≤ ‖iteratedFDeriv ℝ w.length u x‖ := by
      simpa only [directions_norm, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ w.length u x).le_opNorm (directions w)
    _ ≤ lpNorm (iteratedFDeriv ℝ w.length u) ⊤ (bulk Ω) := hb w.length
    _ ≤ smoothWInfty Ω k u := Finset.single_le_sum
      (fun _ _ => lpNorm_nonneg) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))

end BoundaryLayers.HigherEnergy

namespace BoundaryLayers

open HigherEnergy

/-- The last flux has three slow derivatives and no derivative of a fast factor.
SZ16 L3658–3684. -/
public theorem RateHigherLastFluxError.proof : RateHigherLastFluxError.Stmt := by
  intro d m Ω A H ell χ ψ hd hA hAs hψ
  have hd' : 2 ≤ d := by omega
  obtain ⟨K, hK, henergy⟩ := natural_bound (m := m) Ω hd' hA.1
  obtain ⟨M, hM, hcoeff⟩ := periodic_bound
    (fun a : Fin d × Fin d × Fin m × Fin m => fun x => A x a.1 a.2.1 a.2.2.1 a.2.2.2)
    (fun a => ⟨hAs.2 _ _ _ _, fun x z => congrArg (fun T => T a.1 a.2.1 a.2.2.1 a.2.2.2)
      (hAs.1 x z)⟩) 0
  obtain ⟨N, hN, hcell⟩ := periodic_bound
    (fun a : Fin d × Fin d × Fin m => ψ a.1 a.2.1 a.2.2)
    (fun a => ⟨(hψ _ _ _).1, (hψ _ _ _).2.1⟩) 0
  let D : ℝ := (d : ℝ) * m * (d * (d * (d * (m * m * (M * N)))))
  let R := Real.sqrt ((bulk Ω).real univ)
  refine ⟨K * (D * R + 1), by unfold D; positivity, ?_⟩
  intro u v ε hu _ hv
  let G := -(ε ^ 2 • rateHigherLastFlux A ψ ε u)
  have hG : SmoothNear (closure Ω.interior) G := by
    obtain ⟨U, hU, hDU, hu⟩ := hu
    refine ⟨U, hU, hDU, ?_⟩
    apply ContDiffOn.neg
    apply ContDiffOn.smul contDiffOn_const
    apply contDiffOn_euclidean.mpr
    intro a
    have hs : ContDiff ℝ ∞ (fun x : Point d => ε⁻¹ • x) := contDiff_const_smul ε⁻¹
    change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ k, ∑ l, ∑ γ, ∑ β,
      oscillating A ε x a.1 j a.2 γ * ψ k l β (ε⁻¹ • x) γ *
        derivCoord j (derivCoord k (derivCoord l u)) x β) U
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ContDiffOn.sum fun γ _ => ContDiffOn.sum fun β _ =>
        ((((hAs.2 a.1 j a.2 γ).comp hs).mul
          (((contDiff_euclidean.mp (hψ k l β).1) γ).comp hs)).contDiffOn).mul
          ((contDiffOn_euclidean.mp
            (coord_deriv hU (coord_deriv hU (coord_deriv hU hu l) k) j)) β)
  let B := smoothWInfty Ω 3 u
  have hB : 0 ≤ B := slow_nonneg Ω 3 u
  have hpoint : ∀ᵐ x ∂bulk Ω, ‖G x‖ ≤ D * ε ^ 2 * B := by
    filter_upwards [slow_bound Ω 3 hu] with x hx
    have ht : ‖rateHigherLastFlux A ψ ε u x‖ ≤ D * B := by
      have h := euclidean_bound (rateHigherLastFlux A ψ ε u x)
        (B := (Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin d) *
          (Fintype.card (Fin d) * (Fintype.card (Fin m) * (Fintype.card (Fin m) * (M * N * B))))))
      refine le_trans (h ?_) ?_
      · intro a
        change ‖∑ j, ∑ k, ∑ l, ∑ γ, ∑ β,
          oscillating A ε x a.1 j a.2 γ * ψ k l β (ε⁻¹ • x) γ *
            derivCoord j (derivCoord k (derivCoord l u)) x β‖ ≤ _
        apply sum_bound
        intro j
        apply sum_bound
        intro k
        apply sum_bound
        intro l
        apply sum_bound
        intro γ
        apply sum_bound
        intro β
        simp only [norm_mul]
        gcongr
        · exact hcoeff (a.1, j, a.2, γ) [] (by simp) _
        · exact (PiLp.norm_apply_le _ γ).trans (hcell (k, l, β) [] (by simp) _)
        · exact (PiLp.norm_apply_le _ β).trans (hx [j, k, l] (by simp))
      · simp only [D, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        ring_nf
        exact le_rfl
    calc
      ‖G x‖ = ε ^ 2 * ‖rateHigherLastFlux A ψ ε u x‖ := by
        simp [G, norm_smul]
      _ ≤ ε ^ 2 * (D * B) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = _ := by ring
  have hGmem : MemLp G 2 (bulk Ω) := near_mem Ω hG
  have := bulk_finite Ω
  have hnorm := lp_two_bound hGmem (by unfold D; positivity : 0 ≤ D * ε ^ 2 * B) hpoint
  have hgrad : MemLp (gradVec v) 2 (bulk Ω) := near_mem Ω (smooth_grad hv.1)
  have hload : (∫ x, inner ℝ (G x) (gradVec v x) ∂bulk Ω) ≤
      (D * R + 1) * ε ^ 2 * B * normLp 2 (bulk Ω) (gradVec v) := by
    apply (pairing_le hGmem hgrad).trans
    apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
    calc
      normLp 2 (bulk Ω) G ≤ D * ε ^ 2 * B * R := hnorm
      _ = D * R * ε ^ 2 * B := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg ε)) hB
        exact le_add_of_nonneg_right zero_le_one
  have hEll : Elliptic ell (oscillating A ε) := ⟨hA.1, fun x => hA.2 (ε⁻¹ • x)⟩
  have result := henergy hEll (oscillating_smooth hAs ε _) (by unfold D; positivity) hG hv hload
  convert result using 1; ring

end BoundaryLayers
