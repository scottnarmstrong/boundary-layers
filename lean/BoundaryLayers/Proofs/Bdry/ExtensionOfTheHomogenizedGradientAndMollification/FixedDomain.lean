/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Expansion
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Statements.Found.Poincare
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The fixed-domain energy and Hessian bounds in PROOF §5.
The homogeneous comparison equation is the one of KLS L573–578. -/

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BoundaryLayers.BdrySmoothing

variable {d m : ℕ}

private theorem ref_class (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal := by
  left
  refine ⟨1, le_rfl, 0, ?_, ?_⟩
  · simp [dilatedDomain]
  · simp [EqOn]

private theorem const_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set (Point d)) (c : F) : SmoothNear s (fun _ => c) :=
  ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

public theorem smoothCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {u : Point d → F} (hu : SmoothNear S u) (i : Fin d) :
    SmoothNear S (derivCoord i u) := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  exact ⟨U, hU, hSU, (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩

public theorem smooth_memLp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Domain d} {u : Point d → F}
    (hu : SmoothNear (closure Ω.interior) u) : MemLp u 2 (bulk Ω) := by
  obtain ⟨U, _, hU, hu⟩ := hu
  have hc := Ω.bounded.isCompact_closure
  have hcont := hu.continuousOn.mono hU
  have : IsFiniteMeasure (volume.restrict (closure Ω.interior)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcont
  exact (MemLp.of_bound (p := 2) (hcont.aestronglyMeasurable hc.measurableSet) M
    ((ae_restrict_mem hc.measurableSet).mono hM)).mono_measure
      (Measure.restrict_mono_set volume subset_closure)

private theorem coercive {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (v : FluxField d m) (x : Point d) :
    ell * ‖v x‖ ^ 2 ≤ gradientPair A v v x := by
  have hn : gradientNormSq (fun i α => v x (i, α)) = ‖v x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hp : energyForm A x (fun i α => v x (i, α)) = gradientPair A v v x := by
    simp only [energyForm, gradientPair, actOnGradient, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, vec, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [← hn, ← hp]
  exact (hA.2 x _).1

private theorem lpNorm_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {v : X → F} (hv : MemLp v 2 μ) :
    normLp 2 μ v ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [normLp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num [exponent])
    (by norm_num [exponent]) hv.aestronglyMeasurable]
  norm_num [exponent, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

private theorem inner_bound {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure X} {v w : X → F}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ x, inner ℝ (v x) (w x) ∂μ) ≤ normLp 2 μ v * normLp 2 μ w := by
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hv' : MemLp v (exponent 2) μ := by simpa [exponent] using hv
  have hw' : MemLp w (exponent 2) μ := by simpa [exponent] using hw
  have hi : Integrable (fun x => inner ℝ (v x) (w x)) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hv.toLp v) (hw.toLp w)).congr
    filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
    rw [hx, hy]
  calc
    _ ≤ ∫ x, ‖v x‖ * ‖w x‖ ∂μ :=
      integral_mono hi (hv.norm.integrable_mul hw.norm) (fun x => real_inner_le_norm _ _)
    _ ≤ _ := by
      rw [normLp, normLp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num [exponent])
        (by norm_num [exponent]) hv.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num [exponent])
        (by norm_num [exponent]) hw.aestronglyMeasurable]
      simpa [exponent] using integral_mul_norm_le_Lp_mul_Lq h2 hv' hw'

private theorem energy_bound (green : DomainGreen.Stmt) (meanP : ConvexMeanPoincare.Stmt)
    (capP : CapZeroPoincare.Stmt) (Ω : Domain d) (H : Tensor d m) (ell : ℝ)
    (hd : 2 ≤ d) (he : Elliptic ell (fun _ => H)) :
    ∃ C > 0, ∀ (bc : BoundaryCondition) (F u : Field d m),
      SmoothNear (closure Ω.interior) F → BdryTestSolution Ω bc (fun _ => H) F u →
      LpBound 2 (bulk Ω) (gradVec u) (C * normLp 2 (bulk Ω) F) := by
  have hc := ref_class Ω
  obtain ⟨hopen, hne, hconv, hfront, _⟩ := DomainClassBasic.proof Ω _ _ hd hc
  have hdne : Ω.interior ≠ univ := by
    intro h
    have : Nontrivial (Point d) := by
      let i : Fin d := ⟨0, by omega⟩
      exact ⟨⟨basis i, 0, by
        intro hzero
        have := congrArg (fun v : Point d => v i) hzero
        simp [basis] at this⟩⟩
    exact NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)
  obtain ⟨p, hp⟩ := hfront hdne
  obtain ⟨r₀, hr₀⟩ := Ω.bounded.subset_ball p
  let r := max r₀ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrD : Ω.interior ⊆ ball p r := hr₀.trans (ball_subset_ball (le_max_left _ _))
  have heq : Ω.interior ∩ ball p r = Ω.interior := inter_eq_left.mpr hrD
  obtain ⟨Cm, hCm, hm⟩ := meanP hd
  obtain ⟨Cd, hCd, hcap⟩ := capP hd
  let C := (2 * Cm + Cd) * r
  have hC : 0 < C := by dsimp [C]; positivity
  have hdiam (x : Point d) (hx : x ∈ Ω.interior) (y : Point d)
      (hy : y ∈ Ω.interior) : dist x y ≤ 2 * r := by
    have hx' := mem_ball.mp (hrD hx)
    have hy' := mem_ball.mp (hrD hy)
    have ht := dist_triangle x p y
    rw [dist_comm p y] at ht
    linarith
  refine ⟨C / ell, div_pos hC he.1, ?_⟩
  intro bc F u hF hu
  have hpoin : MemLp (gradVec u) 2 (bulk Ω) ∧
      normLp 2 (bulk Ω) u ≤ C * normLp 2 (bulk Ω) (gradVec u) := by
    cases bc with
    | dirichlet =>
      have hv : EqOn u 0 (frontier Ω.interior) := hu.2.2.1
      have h := hcap Ω Ω.interior Ω.normal hc p hp r hr u
        (by rw [heq]; exact hu.1) (hv.mono inter_subset_left)
      rw [heq] at h
      refine ⟨h.1, h.2.2.trans ?_⟩
      have hn : 0 ≤ normLp 2 (bulk Ω) (gradVec u) := lpNorm_nonneg
      dsimp [C, bulk] at hn ⊢
      nlinarith [mul_nonneg (mul_nonneg hCm.le hr.le) hn]
    | conormal =>
      have h := hm Ω.interior (2 * r) hopen hne hconv (by positivity) hdiam u hu.1
      have hzero : volumeMean Ω.interior u = 0 := by
        unfold volumeMean
        change _ • (∫ x, u x ∂bulk Ω) = _
        rw [hu.2.2.2 rfl |>.2, smul_zero]
      refine ⟨h.2.1, ?_⟩
      rw [hzero] at h
      simp only [sub_zero] at h
      refine h.2.2.2.trans ?_
      have hn : 0 ≤ normLp 2 (bulk Ω) (gradVec u) := lpNorm_nonneg
      dsimp [C, bulk] at hn ⊢
      nlinarith [mul_nonneg (mul_nonneg hCd.le hr.le) hn]
  have hgreen := green Ω Ω.interior Ω.normal hd hc (fun _ => H) u u
    (fun i j α β => const_smooth _ (H i j α β)) hu.1 hu.1 (Or.inl Ω.bounded)
  have hboundary : (∫ x, inner ℝ (conormal (fun _ => H) (Ω.normal x) u x) (u x)
      ∂domainSurface Ω.interior) = 0 := by
    rw [← integral_zero (α := Point d) (G := ℝ) (μ := domainSurface Ω.interior)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    cases bc with
    | dirichlet =>
      have hz := hu.2.2.1 hx
      rw [hz]
      simp
    | conormal =>
      rw [hu.2.2.1 x hx]
      simp
  have hbulk : (∫ x in Ω.interior, inner ℝ (ellipticOp (fun _ => H) u x) (u x)) =
      ∫ x, inner ℝ (F x) (u x) ∂bulk Ω := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    rw [hu.2.1 hx]
  have hco := integral_mono ((memLp_two_iff_integrable_sq_norm
    hpoin.1.aestronglyMeasurable).1 hpoin.1 |>.const_mul ell) hgreen.1
    (fun x => coercive he (gradVec u) x)
  rw [integral_const_mul, ← lpNorm_sq hpoin.1] at hco
  change ell * normLp 2 (bulk Ω) (gradVec u) ^ 2 ≤
    ∫ x in Ω.interior, gradientPair (fun _ => H) (gradVec u) (gradVec u) x at hco
  rw [hgreen.2.2.2, hboundary, add_zero, hbulk] at hco
  have hF' := smooth_memLp hF
  have hu' := smooth_memLp hu.1
  have htotal := hco.trans ((inner_bound hF' hu').trans
    (mul_le_mul_of_nonneg_left hpoin.2 lpNorm_nonneg))
  refine ⟨by simpa [exponent] using hpoin.1, ?_⟩
  let z := normLp 2 (bulk Ω) (gradVec u)
  let a := normLp 2 (bulk Ω) F
  change ell * z ^ 2 ≤ a * (C * z) at htotal
  change z ≤ C / ell * a
  by_cases hz : z = 0
  · rw [hz]
    exact mul_nonneg (div_nonneg hC.le he.1.le) lpNorm_nonneg
  have hpz : 0 < z := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hz)
  have hlin : ell * z ≤ C * a := by
    apply (mul_le_mul_iff_right₀ hpz).mp
    nlinarith only [htotal]
  rw [div_mul_eq_mul_div, le_div_iff₀ he.1]
  simpa [mul_comm] using hlin

private theorem constant_coeff_bound (H : Tensor d m) (T : Set (Point d)) :
    ∃ M ≥ (0 : ℝ), ScaledCoeffBound 1 1 T M (fun _ => H) := by
  classical
  let S : Finset ℝ :=
    Finset.univ.image (fun ijab : Fin d × Fin d × Fin m × Fin m =>
      ‖H ijab.1 ijab.2.1 ijab.2.2.1 ijab.2.2.2‖)
  let M : ℝ := ∑ a ∈ S, a
  have hMn : ∀ a ∈ S, 0 ≤ a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact norm_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg hMn
  refine ⟨M, hM, ?_⟩
  show ScaledCoeffBound 1 1 T M (fun _ => H)
  intro i j α β k hk x _
  have hb : ‖H i j α β‖ ≤ M :=
    Finset.single_le_sum hMn (Finset.mem_image.mpr ⟨(i, j, α, β), Finset.mem_univ _, rfl⟩)
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hb
  · rw [pow_one, one_mul, norm_iteratedFDeriv_one]
    change ‖fderiv ℝ (fun _ : Point d => H i j α β) x‖ ≤ M
    rw [fderiv_const_apply, norm_zero]
    exact hM

/-- Fixed-scale estimates for the smooth comparison problem with constant coefficients. -/
public theorem fixed_domain_bounds
    (h2 : GlobalSmoothH2.Stmt)
    (Ω : Domain d) (H : Tensor d m) (ell : ℝ)
    (hd : 2 ≤ d) (he : Elliptic ell (fun _ => H)) :
    ∃ C > 0, ∀ (bc : BoundaryCondition) (F u : Field d m),
      SmoothNear (closure Ω.interior) F → BdryTestSolution Ω bc (fun _ => H) F u →
      MemLp F 2 (bulk Ω) ∧
      LpBound 2 (bulk Ω) (gradVec u) (C * normLp 2 (bulk Ω) F) ∧
      LpBound 2 (bulk Ω) (hessian u) (C * normLp 2 (bulk Ω) F) := by
  obtain ⟨M, hM, hcoeff⟩ := constant_coeff_bound H (closure Ω.interior)
  obtain ⟨Cg, hCg, hg⟩ := energy_bound DomainGreen.proof ConvexMeanPoincare.proof CapZeroPoincare.proof Ω H ell hd he
  obtain ⟨Ch, _, hh⟩ := h2 (m := m) Ω ell M hd he.1 hM
  let C := Cg + Ch * (1 + Cg)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro bc F u hF hu
  have hFm := smooth_memLp hF
  have hgrad := hg bc F u hF hu
  let G : FluxField d m := fun _ => 0
  have hnG : normalFlux Ω.normal G = 0 := by
    funext x
    have hz (i : Fin d) : fluxRow G i x = 0 := by
      ext α
      rfl
    simp only [normalFlux, hz, smul_zero, Finset.sum_const_zero, Pi.zero_apply]
  have hz : MemLp G 2 (bulk Ω) := MemLp.zero
  have hdG : fderiv ℝ G = 0 := by
    funext x
    exact fderiv_const_apply _
  have hdz : MemLp (fderiv ℝ G) 2 (bulk Ω) := by
    rw [hdG]
    exact MemLp.zero (ε := Point d →L[ℝ] Vec (Fin d × Fin m)) (p := 2) (μ := bulk Ω)
  have hgrad' : MemLp (gradVec u) 2 (volume.restrict Ω.interior) := by
    change MemLp (gradVec u) 2 (bulk Ω)
    simpa only [exponent, ENNReal.ofReal_ofNat] using hgrad.1
  have hh' := hh Ω.interior Ω.normal (ref_class Ω) bc 1 (fun _ => H) F u G
    one_pos le_rfl he (fun i j α β => const_smooth _ (H i j α β)) hcoeff hu.1 hF
    (const_smooth _ (0 : Vec (Fin d × Fin m))) hu.2.1 (by
      cases bc
      · exact hu.2.2.1
      · change HasBoundaryCondition .conormal (frontier Ω.interior) Ω.normal (fun _ => H) u
          (normalFlux Ω.normal G)
        rw [hnG]
        exact hu.2.2.1)
    hFm hz hdz hgrad'
  change LpBound 2 (bulk Ω) (hessian u)
    (Ch * (normLp 2 (bulk Ω) F + normLp 2 (bulk Ω) (fderiv ℝ G) +
      (1 : ℝ)⁻¹ * (normLp 2 (bulk Ω) G + normLp 2 (bulk Ω) (gradVec u)))) at hh'
  have hzero : normLp 2 (bulk Ω) G = 0 := lpNorm_zero _ _
  have hdzero : normLp 2 (bulk Ω) (fderiv ℝ G) = 0 := by
    rw [hdG]
    exact lpNorm_zero _ _
  simp only [hzero, hdzero, add_zero, zero_add, inv_one, one_mul] at hh'
  have hn : 0 ≤ normLp 2 (bulk Ω) F := lpNorm_nonneg
  refine ⟨hFm, ⟨hgrad.1, hgrad.2.trans ?_⟩, ⟨hh'.1, hh'.2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn
  · calc
      _ ≤ Ch * (normLp 2 (bulk Ω) F + Cg * normLp 2 (bulk Ω) F) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hgrad.2) (Nat.cast_nonneg Ch)
      _ = (Ch * (1 + Cg)) * normLp 2 (bulk Ω) F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCg.le) hn

end BoundaryLayers.BdrySmoothing
