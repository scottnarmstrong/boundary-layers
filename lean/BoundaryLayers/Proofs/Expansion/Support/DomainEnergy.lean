/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
import BoundaryLayers.Proofs.Expansion.Support.Cutoff
import BoundaryLayers.Proofs.Expansion.Collar.Main
import BoundaryLayers.Proofs.Expansion.DomainGeometry.Strip
import BoundaryLayers.Proofs.Expansion.DomainGeometry.Poincare
import BoundaryLayers.Proofs.Expansion.Bulk.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The energy estimate for zero boundary values in a smooth bounded domain. The equation is tested
with cut-offs of the solution. Expansion paper, (I) and Section 8.3. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.Support

variable {d m : ℕ} {Ω : SmoothDomain d}

private theorem integral_fderiv_zero {G : Point d → ℝ} (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (v : Point d) : ∫ x, fderiv ℝ G x v = 0 := by
  have h1 : Integrable (fun x => fderiv ℝ G x v) :=
    ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ : Point d => (1 : ℝ)) (g := G)
    (by simp) (by simpa using h1)
    (by simpa using hG.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hG.differentiable one_ne_zero) x)
  simpa using h

/-- Zero boundary values and smoothness up to the boundary give `|e| ≤ C dist`. -/
private theorem exists_le_dist (hd : 2 ≤ d) {U : Set (Point d)} (hU : IsOpen U)
    (hsub : closure Ω.interior ⊆ U) {e : Field d m} (he : ContDiffOn ℝ ∞ e U)
    (h0 : EqOn e 0 Ω.boundary) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closure Ω.interior, ‖e x‖ ≤ L * Ω.dist x := by
  have hK : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
    ((he.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  refine ⟨max L 0, le_max_right _ _, fun x hx => ?_⟩
  have hne : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
  obtain ⟨q, hq, hqd⟩ := (Collar.isCompact_boundary Ω).exists_infDist_eq_dist hne x
  have hseg := Collar.segment_nearest_subset_closure hx hq hqd
  have h := (convex_segment x q).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := e)
    (C := max L 0)
    (fun z hz => (he.contDiffAt (hU.mem_nhds (hsub (hseg hz)))).differentiableAt (by simp))
    (fun z hz => (hL z (hseg hz)).trans (le_max_left _ _))
    (right_mem_segment ℝ x q) (left_mem_segment ℝ x q)
  rw [h0 hq, Pi.zero_apply, sub_zero, ← dist_eq_norm] at h
  change _ ≤ max L 0 * infDist x Ω.boundary
  rwa [hqd]

/-- The energy identity, componentwise. `Φ` is the flux and `F` minus its divergence. -/
private theorem identity (hd : 2 ≤ d) {U : Set (Point d)} (hU : IsOpen U)
    (hsub : closure Ω.interior ⊆ U) (e F : Point d → Fin m → ℝ)
    (Φ D : Fin d → Fin m → Point d → ℝ) (he : ∀ α, ContDiffOn ℝ ∞ (fun x => e x α) U)
    (hΦ : ∀ i α, ContDiffOn ℝ ∞ (Φ i α) U)
    (hD : ∀ i α x, D i α x = fderiv ℝ (fun y => e y α) x (basis i))
    (hF : ∀ α x, F x α = -∑ i, fderiv ℝ (Φ i α) x (basis i))
    {L : ℝ} (hL : 0 ≤ L) (heL : ∀ x ∈ closure Ω.interior, ∀ α, ‖e x α‖ ≤ L * Ω.dist x)
    (h : Point d → ℝ) (hh : ∀ x, h x = (∑ i, ∑ α, Φ i α x * D i α x) - ∑ α, F x α * e x α)
    (hhc : ContinuousOn h (closure Ω.interior)) :
    ∫ x in Ω.interior, h x = 0 := by
  have hK : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  have ho : IsOpen Ω.interior := Collar.isOpen_domain Ω
  have hdc : Continuous Ω.dist := continuous_infDist_pt _
  have hne : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
  obtain ⟨col⟩ := Expansion.CollarExists.proof Ω hd
  have hR := col.radius_pos
  obtain ⟨M, hM0, hcut⟩ := exists_cutoff Ω hd col
  -- a bound for the flux
  have hP : ∃ P : ℝ, 0 ≤ P ∧ ∀ i α, ∀ x ∈ closure Ω.interior, ‖Φ i α x‖ ≤ P := by
    obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn
      (f := fun x => fun i α => Φ i α x)
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun α => (hΦ i α).continuousOn.mono hsub)
    exact ⟨max P 0, le_max_right _ _, fun i α x hx =>
      (((norm_le_pi_norm (fun α => Φ i α x) α).trans
        (norm_le_pi_norm (fun i α => Φ i α x) i)).trans (hP x hx)).trans (le_max_left _ _)⟩
  obtain ⟨P, hP0, hP⟩ := hP
  obtain ⟨CS, hCS, hstrip⟩ := Expansion.StripVolume.proof Ω hd
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ρ, hρ0, hρ⟩ := Ω.bounded.subset_ball_lt 0 x₀
  set μ := volume.restrict Ω.interior with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 Ω.bounded.measure_lt_top.ne
  have hhint : Integrable h μ :=
    (hhc.integrableOn_compact hK).mono_set subset_closure
  set K : ℝ := ∑ _i : Fin d, ∑ _α : Fin m, M * P * L * 3 with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  -- the identity with a cut-off at depth `s`
  have hs : ∀ s : ℝ, 0 < s → 3 * s < col.radius → ∃ χ : Point d → ℝ,
      Continuous χ ∧ (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x ∈ Ω.interior, 2 * s ≤ Ω.dist x → χ x = 1) ∧
      ‖∫ x, χ x * h x ∂μ‖ ≤ K * (CS * (3 * s) * ρ ^ (d - 1)) := by
    intro s hs hsr
    obtain ⟨χ, hχ, hχ1, hχout, hχin, hχd, hχflat⟩ := hcut s hs hsr
    refine ⟨χ, hχ.continuous, hχ1, hχin, ?_⟩
    set G : Fin d → Point d → ℝ := fun i x => χ x * ∑ α, Φ i α x * e x α with hG
    have hGout : ∀ i, ∀ x ∉ Ω.interior, G i =ᶠ[𝓝 x] fun _ => 0 := by
      intro i x hx
      filter_upwards [hχout x hx] with y hy
      simp only [hG, hy, zero_mul]
    have hGs : ∀ i, ContDiff ℝ 1 (G i) := by
      intro i
      refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : x ∈ Ω.interior
      swap
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hGout i x hx)
      have hxU : U ∈ 𝓝 x := hU.mem_nhds (hsub (subset_closure hx))
      refine (hχ.of_le (mod_cast le_top)).contDiffAt.mul (ContDiffAt.sum fun α _ => ?_)
      exact (((hΦ i α).contDiffAt hxU).of_le (mod_cast le_top)).mul
        (((he α).contDiffAt hxU).of_le (mod_cast le_top))
    have hGc : ∀ i, HasCompactSupport (G i) := fun i =>
      HasCompactSupport.intro hK fun x hx =>
        (hGout i x fun h' => hx (subset_closure h')).eq_of_nhds
    have hzero : ∀ i, ∫ x, fderiv ℝ (G i) x (basis i) ∂μ = 0 := by
      intro i
      rw [hμ, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_fderiv_zero (hGs i) (hGc i) _
      · intro x hx
        rw [(hGout i x hx).fderiv_eq, fderiv_fun_const]
        rfl
    set r : Point d → ℝ := fun x =>
      ∑ i, fderiv ℝ χ x (basis i) * ∑ α, Φ i α x * e x α with hr
    have hsum : ∀ x ∈ Ω.interior, ∑ i, fderiv ℝ (G i) x (basis i) = χ x * h x + r x := by
      intro x hx
      have hxU : U ∈ 𝓝 x := hU.mem_nhds (hsub (subset_closure hx))
      have h1 : ∀ i α, DifferentiableAt ℝ (Φ i α) x := fun i α =>
        ((hΦ i α).contDiffAt hxU).differentiableAt (by simp)
      have h2 : ∀ α, DifferentiableAt ℝ (fun y => e y α) x := fun α =>
        ((he α).contDiffAt hxU).differentiableAt (by simp)
      have h3 : ∀ i, fderiv ℝ (G i) x (basis i) =
          χ x * (∑ α, (Φ i α x * D i α x + e x α * fderiv ℝ (Φ i α) x (basis i))) +
            fderiv ℝ χ x (basis i) * ∑ α, Φ i α x * e x α := by
        intro i
        have hχx : HasFDerivAt χ (fderiv ℝ χ x) x :=
          ((hχ.differentiable (by simp)) x).hasFDerivAt
        have hS := HasFDerivAt.fun_sum (u := Finset.univ) fun α (_ : α ∈ Finset.univ) =>
          (h1 i α).hasFDerivAt.fun_mul (h2 α).hasFDerivAt
        rw [(hχx.fun_mul hS).fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul, hD]
        ring
      have h4 : ∑ α, F x α * e x α = -∑ i, ∑ α, e x α * fderiv ℝ (Φ i α) x (basis i) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hF, neg_mul, Finset.sum_mul]
        simp only [mul_comm]
      simp only [h3, hr, hh, h4, sub_neg_eq_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hint1 : Integrable (fun x => χ x * h x) μ :=
      hhint.bdd_mul hχ.continuous.aestronglyMeasurable (Eventually.of_forall hχ1)
    have hint2 : ∀ i, Integrable (fun x => fderiv ℝ (G i) x (basis i)) μ := fun i =>
      ((((hGs i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport
        ((hGc i).fderiv_apply (𝕜 := ℝ) _)).restrict
    have hae : (fun x => ∑ i, fderiv ℝ (G i) x (basis i)) =ᵐ[μ] fun x => χ x * h x + r x := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using hsum x hx
    have hintr : Integrable r μ := by
      refine (((integrable_finsetSum Finset.univ fun i _ => hint2 i).sub hint1).congr ?_)
      filter_upwards [hae] with x hx
      simp only [Pi.sub_apply, hx, add_sub_cancel_left]
    have htot : ∫ x, χ x * h x ∂μ = -∫ x, r x ∂μ := by
      have h1 : ∫ x, χ x * h x + r x ∂μ = 0 := by
        rw [← integral_congr_ae hae, integral_finsetSum _ fun i _ => hint2 i]
        exact Finset.sum_eq_zero fun i _ => hzero i
      rw [integral_add hint1 hintr] at h1
      linarith
    set S := {y ∈ Ω.interior ∩ ball x₀ ρ | Ω.dist y < 3 * s} with hS
    have hSm : MeasurableSet S :=
      ((ho.inter isOpen_ball).inter (isOpen_lt hdc continuous_const)).measurableSet
    have hrb : ∀ x ∈ Ω.interior, ‖r x‖ ≤ S.indicator (fun _ => K) x := by
      intro x hx
      by_cases h3 : 3 * s ≤ Ω.dist x
      · have : r x = 0 := by simp [hr, hχflat x hx h3]
        rw [this, norm_zero]
        exact indicator_nonneg (fun _ _ => hK0) _
      rw [not_le] at h3
      rw [indicator_of_mem (show x ∈ S from ⟨⟨hx, hρ hx⟩, h3⟩), hKdef]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      have h5 : ‖fderiv ℝ χ x (basis i)‖ ≤ M / s := by
        refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
        rw [show ‖basis i‖ = 1 by simp [basis], mul_one]
        exact hχd x
      have h6 : ‖e x α‖ ≤ L * (3 * s) :=
        (heL x (subset_closure hx) α).trans (mul_le_mul_of_nonneg_left h3.le hL)
      rw [norm_mul, norm_mul]
      refine (mul_le_mul h5 (mul_le_mul (hP i α x (subset_closure hx)) h6 (norm_nonneg _) hP0)
        (by positivity) (div_nonneg hM0 hs.le)).trans (le_of_eq ?_)
      field_simp
    have hSfin : volume S ≠ ⊤ :=
      ne_top_of_le_ne_top Ω.bounded.measure_lt_top.ne (measure_mono fun y hy => hy.1.1)
    have hSvol : volume.real S ≤ CS * (3 * s) * ρ ^ (d - 1) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hstrip x₀ ρ (3 * s) hρ0 (by positivity))
    rw [htot, norm_neg]
    refine (norm_integral_le_of_norm_le (g := S.indicator fun _ => K)
      ((integrable_const K).indicator hSm) ?_).trans ?_
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using hrb x hx
    rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hSvol) hK0
    exact ENNReal.toReal_mono hSfin (Measure.restrict_apply_le _ _)
  -- the limit `s → 0`
  choose! χ hχc hχ1 hχin hχb using hs
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ 3 * s < col.radius := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < col.radius / 3 by positivity)] with s hs
    exact ⟨hs.1, by linarith [hs.2]⟩
  have hlim : Tendsto (fun s => ∫ x, χ s x * h x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, h x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖h x‖) ?_ ?_ hhint.norm ?_
    · filter_upwards [hsmall] with s hs
      exact (hχc s hs.1 hs.2).aestronglyMeasurable.mul hhint.aestronglyMeasurable
    · filter_upwards [hsmall] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 s hs.1 hs.2 x)
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have hpos : 0 < Ω.dist x :=
        (isClosed_frontier.notMem_iff_infDist_pos ⟨x₀, hx₀⟩).1 fun hb =>
          (ho.frontier_eq ▸ hb : x ∈ closure Ω.interior \ Ω.interior).2 hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall, Ioo_mem_nhdsGT (half_pos hpos)] with s hs hs'
      rw [hχin s hs.1 hs.2 x hx (by linarith [hs'.2]), one_mul]
  have hlim0 : Tendsto (fun s => ∫ x, χ s x * h x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => K * (CS * (3 * s) * ρ ^ (d - 1))) ?_ ?_
    · filter_upwards [hsmall] with s hs using hχb s hs.1 hs.2
    · have h : Continuous fun s : ℝ => K * (CS * (3 * s) * ρ ^ (d - 1)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim hlim0

end BoundaryLayers.Support

namespace BoundaryLayers

open Support

/-- The energy inequality and the energy estimates for zero boundary values. Expansion paper, (I) and
Section 8.3. -/
public theorem Expansion.DomainEnergy.proof : Expansion.DomainEnergy.Stmt := by
  intro d Ω hd
  obtain ⟨CP, hCP, hpoin⟩ := Expansion.DomainPoincare.proof Ω hd
  have hne : Ω.boundary.Nonempty := Collar.nonempty_boundary Ω (by omega)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ρ, hρ0, hρ⟩ := Ω.bounded.subset_ball_lt 0 p
  set A := CP * ρ with hA
  have hA0 : 0 < A := mul_pos hCP hρ0
  refine ⟨max A (A * A), lt_max_of_lt_left hA0, ?_⟩
  intro m ell B e hell hB he h0 μ
  have hK : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  have ho : IsOpen Ω.interior := Collar.isOpen_domain Ω
  -- a common neighbourhood for the solution and the coefficients
  obtain ⟨Ue, hUe, hsube, hes⟩ := he
  choose V hV hsubV hVs using hB
  set U := Ue ∩ ⋂ i, ⋂ j, ⋂ α, ⋂ β, V i j α β with hUdef
  have hU : IsOpen U := hUe.inter <| isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite
    fun j => isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => hV i j α β
  have hsub : closure Ω.interior ⊆ U := subset_inter hsube <| subset_iInter fun i =>
    subset_iInter fun j => subset_iInter fun α => subset_iInter fun β => hsubV i j α β
  have hBs : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => B x i j α β) U := fun i j α β =>
    (hVs i j α β).mono fun x hx =>
      mem_iInter.1 (mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hx.2 i) j) α) β
  have heU : ContDiffOn ℝ ∞ e U := hes.mono inter_subset_left
  have hec : ∀ α, ContDiffOn ℝ ∞ (fun x => e x α) U := fun α =>
    (EuclideanSpace.proj α : Value m →L[ℝ] ℝ).contDiff.comp_contDiffOn heU
  set D : Fin d → Fin m → Point d → ℝ := fun i α x => derivCoord i e x α with hDdef
  have hDs : ∀ i α, ContDiffOn ℝ ∞ (D i α) U := fun i α =>
    (EuclideanSpace.proj α : Value m →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((heU.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  set Φ : Fin d → Fin m → Point d → ℝ :=
    fun i α x => ∑ j, ∑ β, B x i j α β * D j β x with hΦdef
  have hΦ : ∀ i α, ContDiffOn ℝ ∞ (Φ i α) U := fun i α =>
    ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => (hBs i j α β).mul (hDs j β)
  set F : Point d → Fin m → ℝ := fun x α => -∑ i, fderiv ℝ (Φ i α) x (basis i) with hFdef
  have hD : ∀ i α, ∀ x ∈ U, D i α x = fderiv ℝ (fun y => e y α) x (basis i) := by
    intro i α x hx
    have h1 := ((heU.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (EuclideanSpace.proj α : Value m →L[ℝ] ℝ).hasFDerivAt.comp x h1
    change _ = fderiv ℝ ((EuclideanSpace.proj α : Value m →L[ℝ] ℝ) ∘ e) x (basis i)
    rw [h2.fderiv]
    rfl
  have hop : ∀ x ∈ U, ellipticOp B e x = vec (F x) := by
    intro x hx
    ext α
    have h1 : ∀ i, (derivCoord i (flux B e i) x) α = fderiv ℝ (Φ i α) x (basis i) := by
      intro i
      have h2 : DifferentiableAt ℝ (flux B e i) x := by
        refine (differentiableAt_piLp 2).2 fun β => ?_
        exact ((hΦ i β).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      have h3 := (EuclideanSpace.proj α : Value m →L[ℝ] ℝ).hasFDerivAt.comp x h2.hasFDerivAt
      change _ = fderiv ℝ ((EuclideanSpace.proj α : Value m →L[ℝ] ℝ) ∘ flux B e i) x (basis i)
      rw [h3.fderiv]
      rfl
    simp only [ellipticOp, vec, hFdef, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, h1]
  set E : Point d → ℝ := fun x => ∑ i, ∑ α, Φ i α x * D i α x with hEdef
  have hEc : ContinuousOn E U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun α _ =>
      (hΦ i α).continuousOn.mul (hDs i α).continuousOn
  have hFc : ∀ α, ContinuousOn (fun x => F x α) U := fun α =>
    (continuousOn_finsetSum _ fun i _ =>
      ((hΦ i α).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).neg
  have hopc : ContinuousOn (ellipticOp B e) U :=
    ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hFc)).congr hop
  set w : Point d → ℝ := fun x => ∑ α, F x α * e x α with hwdef
  have hwc : ContinuousOn w U :=
    continuousOn_finsetSum _ fun α _ => (hFc α).mul (hec α).continuousOn
  -- the identity
  obtain ⟨L, hL, heL⟩ := exists_le_dist (Ω := Ω) hd hU hsub heU h0
  have hFex : ∀ α x, x ∈ U → F x α = -∑ i, fderiv ℝ (Φ i α) x (basis i) := fun α x _ => rfl
  have hid : ∫ x in Ω.interior, (E x - w x) = 0 := by
    -- `D` is replaced by the derivative of the components, which agrees with it on `U`
    set D' : Fin d → Fin m → Point d → ℝ :=
      fun i α x => fderiv ℝ (fun y => e y α) x (basis i) with hD'
    have h := identity (Ω := Ω) hd hU hsub (fun x α => e x α) F Φ D' hec hΦ
      (fun _ _ _ => rfl) (fun _ _ => rfl) hL
      (fun x hx α => (PiLp.norm_apply_le (e x) α).trans (heL x hx))
      (fun x => (∑ i, ∑ α, Φ i α x * D' i α x) - w x) (fun _ => rfl)
    have heq : EqOn (fun x => E x - w x) (fun x => (∑ i, ∑ α, Φ i α x * D' i α x) - w x) U := by
      intro x hx
      simp only [hEdef, hD', hD _ _ x hx]
    rw [setIntegral_congr_fun ho.measurableSet
      (heq.mono (subset_closure.trans hsub))]
    exact h (((hEc.sub hwc).congr heq.symm).mono hsub)
  -- the estimates
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 Ω.bounded.measure_lt_top.ne
  have hmem : ∀ {Y : Type} [NormedAddCommGroup Y] (f : Point d → Y),
      ContinuousOn f U → MemLp f (exponent 2) μ := fun f hf =>
    ExpBulk.memLp_of_continuousOn hK subset_closure ho.measurableSet (hf.mono hsub)
  have hint : ∀ f : Point d → ℝ, ContinuousOn f U → Integrable f μ := fun f hf =>
    ((hf.mono hsub).integrableOn_compact hK).mono_set subset_closure
  have hgc : ContinuousOn (gradVec e) U :=
    ExpBulk.continuousOn_gradVec ⟨U, hU, subset_rfl, heU⟩
  have hme := hmem e heU.continuousOn
  have hmg := hmem _ hgc
  have hmF := hmem _ hopc
  set Ne := normLp 2 μ e with hNe
  set Ng := normLp 2 μ (gradVec e) with hNg
  set NF := normLp 2 μ (ellipticOp B e) with hNF
  have hNg0 : 0 ≤ Ng := ExpBulk.normLp_nonneg' _
  have hNF0 : 0 ≤ NF := ExpBulk.normLp_nonneg' _
  have hP : Ne ≤ A * Ng := by
    have h := hpoin p hp ρ hρ0 e ⟨Ue, hUe, (closure_mono inter_subset_left).trans hsube, hes⟩
      (h0.mono inter_subset_left)
    rw [inter_eq_left.2 hρ] at h
    exact h.2
  have hcoer : ell * Ng ^ 2 ≤ ∫ x, E x ∂μ := by
    rw [ExpBulk.normLp_sq hmg.aestronglyMeasurable, ← integral_const_mul]
    refine integral_mono ((ExpBulk.integrable_sq hmg).const_mul ell) (hint E hEc) fun x => ?_
    have h1 : ‖gradVec e x‖ ^ 2 = gradientNormSq (fun i α => D i α x) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [gradientNormSq, gradVec, vec, hDdef]
    have h2 : energyForm B x (fun i α => D i α x) = E x := by
      simp only [energyForm, hEdef, hΦdef, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun β _ => by ring
    change ell * ‖gradVec e x‖ ^ 2 ≤ E x
    rw [h1, ← h2]
    exact (hell.2 x _).1
  have hEw : ∫ x, E x ∂μ = ∫ x, w x ∂μ := by
    have h := hid
    rw [integral_sub (hint E hEc) (hint w hwc), sub_eq_zero] at h
    exact h
  have hwin : ∀ᵐ x ∂μ, w x = inner ℝ (ellipticOp B e x) (e x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [hop x (hsub (subset_closure hx)), PiLp.inner_apply]
    simp only [hwdef, vec, RCLike.inner_apply, conj_trivial, mul_comm]
  have hup : ∫ x, w x ∂μ ≤ NF * Ne := by
    refine le_trans ?_ (ExpBulk.integral_mul_le hmF hme)
    refine integral_mono_ae (hint w hwc) ?_ ?_
    · exact hint _ ((hopc.norm).mul heU.continuousOn.norm)
    filter_upwards [hwin] with x h1
    rw [h1]
    exact real_inner_le_norm _ _
  have hell0 : 0 < ell := hell.1
  have hG : Ng ≤ A * ell⁻¹ * NF := by
    have h1 : ell * Ng ^ 2 ≤ NF * (A * Ng) :=
      hcoer.trans (hEw.le.trans (hup.trans (mul_le_mul_of_nonneg_left hP hNF0)))
    rcases hNg0.eq_or_lt with h | h
    · rw [← h]
      positivity
    have h2 : ell * Ng ≤ A * NF := le_of_mul_le_mul_right (by nlinarith only [h1]) h
    have h3 : A * ell⁻¹ * NF = A * NF / ell := by ring
    rw [h3, le_div_iff₀ hell0, mul_comm]
    exact h2
  have h2 : exponent 2 = 2 := by simp [exponent]
  refine ⟨by simpa only [h2] using hmF, ⟨hme, ?_⟩, ⟨hmg, ?_⟩, ?_⟩
  · refine hP.trans ((mul_le_mul_of_nonneg_left hG hA0.le).trans ?_)
    rw [show A * (A * ell⁻¹ * NF) = A * A * ell⁻¹ * NF by ring]
    gcongr
    exact le_max_right _ _
  · refine hG.trans ?_
    gcongr
    exact le_max_left _ _
  · rw [← ExpBulk.normLp_sq hmg.aestronglyMeasurable, ← integral_congr_ae hwin]
    exact (hcoer.trans hEw.le).trans (le_abs_self _)

end BoundaryLayers
