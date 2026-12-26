/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Boundary
public import BoundaryLayers.Proofs.Lip.DirichletDual.Adjoint
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Boundary estimates from the localized adjoint, PROOF §3.2. The
adjoint conormal is AKMP L394–398, with boundary depth in L402.
The supremum estimate is SLN L8384–8391. -/

open MeasureTheory Set Metric Filter Function
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers
namespace DirichletDual

variable {d m : ℕ}

private theorem finiteSurface (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨C, _, hC⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨r, hr, hcover⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hball : (univ : Set (Point d)) ≤ᵐ[surface Ω] ball 0 r :=
    hae.mono fun x hx _ => hcover hx
  exact ⟨(measure_mono_ae hball).trans_lt
    ((hC _ _ (reference Ω) 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

private theorem weightTop {Ω : Domain d} {x : Point d} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ y ∈ boundary Ω, δ ≤ dist x y) :
    MemLp (fun y => (dist x y) ^ (-(d : ℝ))) ⊤ (surface Ω) := by
  apply memLp_top_of_bound
    (by
      simp only [Real.rpow_neg dist_nonneg, Real.rpow_natCast]
      exact (((continuous_const.dist continuous_id).measurable.pow_const d).inv).aestronglyMeasurable)
    (δ ^ (-(d : ℝ)))
  filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
    (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos hδ (hx y hy) (neg_nonpos.mpr (Nat.cast_nonneg _))

private theorem dyadicPower {δ S : ℝ} (hδ : 0 < δ) (hd : 2 ≤ d) (j : ℕ) :
    δ * ((2 : ℝ) ^ j * δ) ^ (-(d : ℝ)) *
        (S * ((2 : ℝ) ^ (j + 1) * δ) ^ (d - 1)) =
      S * (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ j := by
  let r := (2 : ℝ) ^ j * δ
  have hr : 0 < r := by dsimp [r]; positivity
  have houter : (2 : ℝ) ^ (j + 1) * δ = 2 * r := by rw [pow_succ']; ring
  have hpow : r ^ d = r ^ (d - 1) * r := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [houter]
  change δ * r ^ (-(d : ℝ)) * (S * (2 * r) ^ (d - 1)) = _
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, hpow, mul_pow, div_pow, one_pow]
  have h₂ : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp [r]
  ring

private theorem dyadicMass (Ω : Domain d) [IsFiniteMeasure (surface Ω)] (hd : 2 ≤ d)
    (S : ℝ) (hS : 0 < S)
    (hball : ∀ (x : Point d) (r : ℝ), 0 < r →
      surface Ω (ball x r) ≤ ENNReal.ofReal (S * r ^ (d - 1)))
    {x : Point d} {δ : ℝ} (hδ : 0 < δ) (hx : ∀ y ∈ boundary Ω, δ ≤ dist x y) :
    Integrable (fun y => δ * (dist x y) ^ (-(d : ℝ))) (surface Ω) ∧
    (∫ y, δ * (dist x y) ^ (-(d : ℝ)) ∂surface Ω) ≤ 2 * S * 2 ^ (d - 1) := by
  let R : ℕ → ℝ := fun j => (2 : ℝ) ^ j * δ
  let E : ℕ → Set (Point d) := fun j => {y | R j ≤ dist x y ∧ dist x y < R (j + 1)}
  let w : Point d → ℝ := fun y => δ * (dist x y) ^ (-(d : ℝ))
  have hw : Integrable w (surface Ω) :=
    ((weightTop hδ hx).mono_exponent (show (1 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable (by norm_num)
      |>.const_mul δ
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hRm : StrictMono R := fun j k hjk =>
    mul_lt_mul_of_pos_right (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2) hjk) hδ
  have hE (j : ℕ) : MeasurableSet (E j) :=
    (measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable).inter
      (measurableSet_lt (continuous_const.dist continuous_id).measurable measurable_const)
  have hdj : Pairwise (Disjoint on E) := by
    intro j k hjk
    wlog h : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (le_of_not_gt h) hjk.symm)).symm
    exact disjoint_left.2 fun y hy hz => (not_lt_of_ge
      ((hRm.monotone (Nat.succ_le_of_lt h)).trans hz.1)) hy.2
  have hcover : ∀ᵐ y ∂surface Ω, y ∈ ⋃ j, E j := by
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))] with y hy
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist x y / δ) (by norm_num : (1 : ℝ) < 2)
    have hkr : dist x y < R k := (div_lt_iff₀ hδ).mp hk
    have he : ∃ j, dist x y < R (j + 1) := ⟨k, hkr.trans (hRm (Nat.lt_succ_self k))⟩
    let j := Nat.find he
    refine mem_iUnion.mpr ⟨j, ?_, Nat.find_spec he⟩
    cases hj : j with
    | zero => simpa [R] using hx y hy
    | succ i =>
      exact le_of_not_gt (Nat.find_min he (by omega : i < Nat.find he))
  have hring (j : ℕ) : (∫ y in E j, w y ∂surface Ω) ≤
      S * (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ j := by
    have hsub : E j ⊆ ball x (R (j + 1)) :=
      fun y hy => mem_ball.mpr (by rw [dist_comm]; exact hy.2)
    have hm := (measure_mono hsub).trans (hball x _ (hR _))
    have hm' : (surface Ω).real (E j) ≤ S * R (j + 1) ^ (d - 1) := by
      have hp : 0 ≤ S * R (j + 1) ^ (d - 1) := by positivity
      simpa [Measure.real, ENNReal.toReal_ofReal hp] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    have hbound : (∫ y in E j, w y ∂surface Ω) ≤
        (surface Ω).real (E j) * (δ * R j ^ (-(d : ℝ))) := by
      change _ ≤ (surface Ω).real (E j) • (δ * R j ^ (-(d : ℝ)))
      rw [← setIntegral_const]
      apply integral_mono_ae hw.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_mem (hE j)] with y hy
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hR j) hy.1 (neg_nonpos.mpr (Nat.cast_nonneg _))) hδ.le
    calc
      _ ≤ _ := hbound
      _ ≤ (δ * R j ^ (-(d : ℝ))) * (S * R (j + 1) ^ (d - 1)) := by
        rw [mul_comm ((surface Ω).real (E j))]
        exact mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = _ := dyadicPower hδ hd j
  refine ⟨hw, ?_⟩
  have hfull : (∫ y, w y ∂surface Ω) = ∫ y in ⋃ j, E j, w y ∂surface Ω := by
    rw [← integral_indicator (MeasurableSet.iUnion hE)]
    exact integral_congr_ae (hcover.mono fun y hy => (indicator_of_mem hy w).symm)
  rw [hfull, integral_iUnion hE hdj hw.integrableOn]
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  calc
    _ ≤ ∑' j : ℕ, S * (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ j :=
      (hasSum_integral_iUnion hE hdj hw.integrableOn).summable.tsum_le_tsum hring (hg.mul_left _)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring


private theorem compactTop {S : Set (Point d)} {μ : Measure (Point d)}
    {u : Field d m} (hS : IsCompact S) (hu : ContinuousOn u S) :
    MemLp u ⊤ (μ.restrict S) := by
  obtain ⟨M, hM⟩ := hS.bddAbove_image hu.norm
  exact memLp_top_of_bound (hu.aestronglyMeasurable hS.measurableSet) M
    ((ae_restrict_mem hS.measurableSet).mono fun x hx => hM (mem_image_of_mem _ hx))

private theorem compactBounds {Ω : Domain d} {A : Coeff d m} {g u : Field d m}
    (hu : ClassicalDirichlet Ω A g u) :
    MemLp g ⊤ (surface Ω) ∧ MemLp u ⊤ (bulk Ω) := by
  obtain ⟨O, _, hO, hsu⟩ := hu.1
  have hK := Ω.bounded.isCompact_closure
  refine ⟨?_, (compactTop hK (hsu.continuousOn.mono hO)).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)⟩
  have hb := hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have ht : MemLp u ⊤ (surface Ω) :=
    compactTop hb (hsu.continuousOn.mono (frontier_subset_closure.trans hO))
  exact ht.ae_eq ((ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
    (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))).mono fun _ hx => hu.2.2 hx)

private theorem finiteCoefficient {A : Coeff d m} (hA : SmoothCoefficients A) (k : ℕ) :
    ∃ M ≥ 0, CoefficientBound k M A := by
  let box : Set (Fin d → ℝ) := univ.pi fun _ => Icc (0 : ℝ) 1
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let K := e ⁻¹' box
  have hK : IsCompact K := e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hb (p : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m) :
      ∃ b : ℝ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ p.1.val (fun y => A y p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) x‖ ≤ b := by
    have hc := (hA.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).continuous_iteratedFDeriv
      (m := p.1.val) (by simp)
    obtain ⟨b, hb⟩ := hK.bddAbove_image hc.norm.continuousOn
    exact ⟨b, fun x hx => hb (mem_image_of_mem _ hx)⟩
  choose b hb using hb
  obtain ⟨M, hM⟩ := (finite_range b).bddAbove
  refine ⟨max 0 M, le_max_left _ _, fun j hj x hx i l α β => ?_⟩
  let p : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m := (⟨j, Nat.lt_succ_of_le hj⟩, i, l, α, β)
  exact (hb p x (mem_univ_pi.mpr fun a => Ico_subset_Icc_self (hx a))).trans
    ((hM (mem_range_self p)).trans (le_max_right _ _))

private theorem conormalBound {A : Coeff d m} {M : ℝ} (hM : 0 ≤ M)
    {x n : Point d} (hn : ‖n‖ ≤ 1) (hA : ∀ i j α β, ‖A x i j α β‖ ≤ M)
    (u : Field d m) :
    ‖conormal A n u x‖ ≤ ((d : ℝ) * (Real.sqrt m * ((d : ℝ) * m * M))) * ‖gradVec u x‖ := by
  let B := (d : ℝ) * m * M * ‖gradVec u x‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrow (i : Fin d) : ‖flux A u i x‖ ≤ Real.sqrt m * B := by
    have he (α : Fin m) : ‖flux A u i x α‖ ≤ B := by
      change ‖∑ j, ∑ β, A x i j α β * gradVec u x (j, β)‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin d, ∑ _β : Fin m, M * ‖gradVec u x‖ := by
          refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun β _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hA i j α β) (PiLp.norm_apply_le (gradVec u x) (j, β))
            (norm_nonneg _) hM
        _ = B := by simp [B, nsmul_eq_mul, mul_assoc]
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (he α) 2)
  calc
    _ ≤ ∑ i : Fin d, ‖n i • flux A u i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, Real.sqrt m * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      simpa using mul_le_mul ((PiLp.norm_apply_le n i).trans hn) (hrow i)
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [nsmul_eq_mul, B]; ring

private theorem greenPair {Ω : Domain d} (hd : 2 ≤ d) (hO : IsOpen Ω.interior)
    {A : Coeff d m} (hA : SmoothCoeffNear (closure Ω.interior) A)
    {u g F φ : Field d m} (hu : ClassicalDirichlet Ω A g u)
    (hφ : SmoothNear (closure Ω.interior) φ) (hF : EqOn (ellipticOp (adjoint A) φ) F Ω.interior)
    (hz : EqOn φ 0 (boundary Ω)) :
    Integrable (fun x => inner ℝ (F x) (u x)) (bulk Ω) ∧
    (∫ x, inner ℝ (F x) (u x) ∂bulk Ω) =
      -(∫ y, inner ℝ (conormal (adjoint A) (Ω.normal y) φ y) (g y) ∂surface Ω) := by
  have hbulk : ∀ᵐ x ∂bulk Ω, x ∈ Ω.interior := ae_restrict_mem hO.measurableSet
  have hsurf : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω := ae_restrict_mem isClosed_frontier.measurableSet
  have hA' : SmoothCoeffNear (closure Ω.interior) (adjoint A) :=
    fun i j α β => hA j i β α
  have hp := (DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    A u φ hA hu.1 hφ (.inl Ω.bounded)).2.2.2
  obtain ⟨_, haI, _, ha⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (reference Ω)
    (adjoint A) φ u hA' hφ hu.1 (.inl Ω.bounded)
  have hpF : (∫ x, inner ℝ (ellipticOp A u x) (φ x) ∂bulk Ω) = 0 := by
    rw [← integral_zero (μ := bulk Ω) (G := ℝ)]
    exact integral_congr_ae (hbulk.mono fun _ hx => by simp [hu.2.1 hx])
  have hpB : (∫ x, inner ℝ (conormal A (Ω.normal x) u x) (φ x) ∂surface Ω) = 0 := by
    rw [← integral_zero (μ := surface Ω) (G := ℝ)]
    exact integral_congr_ae (hsurf.mono fun _ hx => by simp [hz hx])
  have haF : (fun x => inner ℝ (ellipticOp (adjoint A) φ x) (u x)) =ᵐ[bulk Ω]
      fun x => inner ℝ (F x) (u x) := hbulk.mono fun _ hx => by simpa only using congrArg (fun q => inner ℝ q (u _)) (hF hx)
  have haB : (∫ y, inner ℝ (conormal (adjoint A) (Ω.normal y) φ y) (u y) ∂surface Ω) =
      ∫ y, inner ℝ (conormal (adjoint A) (Ω.normal y) φ y) (g y) ∂surface Ω :=
    integral_congr_ae (hsurf.mono fun y hy => by
      change inner ℝ (conormal (adjoint A) (Ω.normal y) φ y) (u y) = _
      rw [hu.2.2 hy])
  change (∫ x, gradientPair A (gradVec u) (gradVec φ) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp A u x) (φ x) ∂bulk Ω) +
    ∫ x, inner ℝ (conormal A (Ω.normal x) u x) (φ x) ∂surface Ω at hp
  change (∫ x, gradientPair (adjoint A) (gradVec φ) (gradVec u) x ∂bulk Ω) =
    (∫ x, inner ℝ (ellipticOp (adjoint A) φ x) (u x) ∂bulk Ω) +
    ∫ x, inner ℝ (conormal (adjoint A) (Ω.normal x) φ x) (u x) ∂surface Ω at ha
  simp_rw [pairTranspose, hp, hpF, hpB, integral_congr_ae haF, haB] at ha
  exact ⟨haI.congr haF, by linarith⟩

private theorem pointFromTests {D : Set (Point d)} (hD : IsOpen D)
    {x : Point d} {s K : ℝ} (hs : 0 < s) (hball : ball x s ⊆ D) (hK : 0 ≤ K)
    {u : Field d m} (hu : ContinuousAt u x)
    (hpair : ∀ F : Field d m, EnergyTest .dirichlet (ball x s) F →
      Integrable (fun y => inner ℝ (F y) (u y)) (volume.restrict D) ∧
      |∫ y in D, inner ℝ (F y) (u y)| ≤ K * normLp 1 (volume.restrict D) F) :
    ‖u x‖ ≤ K := by
  by_contra! h
  have hpos : 0 < ‖u x‖ := hK.trans_lt h
  let a := (‖u x‖ ^ 2 + K * ‖u x‖) / 2
  have ha : K * ‖u x‖ < a := by
    dsimp [a]
    nlinarith [mul_pos (sub_pos.mpr h) hpos]
  have hax : a < inner ℝ (u x) (u x) := by
    rw [real_inner_self_eq_norm_sq]
    dsimp [a]
    nlinarith [mul_pos (sub_pos.mpr h) hpos]
  have hv : ContinuousAt (fun y => inner ℝ (u x) (u y)) x := continuousAt_const.inner hu
  obtain ⟨t, ht, hv⟩ := Metric.mem_nhds_iff.mp (hv.eventually (lt_mem_nhds hax))
  let r := min s t / 2
  have hr : 0 < r := half_pos (lt_min hs ht)
  have hrs : r < s := (half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _)
  have hrt : r < t := (half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let k := b.normed (volume : Measure (Point d))
  let F : Field d m := fun y => k y • u x
  have hkS : tsupport k ⊆ ball x s := by
    rw [b.tsupport_normed_eq]
    exact closedBall_subset_ball hrs
  have hFS : tsupport F ⊆ tsupport k := tsupport_smul_subset_left _ _
  have hF : EnergyTest .dirichlet (ball x s) F :=
    ⟨b.contDiff_normed.smul contDiff_const, b.hasCompactSupport_normed.of_isClosed_subset
      (isClosed_tsupport _) hFS, fun _ => hFS.trans hkS⟩
  have hkMass : (∫ y in D, k y) = 1 := by
    rw [← integral_indicator hD.measurableSet, ← b.integral_normed (μ := volume)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change D.indicator k y = k y
      by_cases hy : y ∈ D
      · simp [hy]
      · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport
          (fun hz => hy (hball (hkS hz)))]
  have hFnorm : normLp 1 (volume.restrict D) F = ‖u x‖ := by
    rw [normLp, show exponent 1 = 1 by norm_num [exponent],
      lpNorm_one_eq_integral_norm hF.1.continuous.aestronglyMeasurable]
    have he (y : Point d) : ‖F y‖ = ‖u x‖ * k y := by
      change ‖k y • u x‖ = _
      rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y), mul_comm]
    simp_rw [he, integral_const_mul, hkMass, mul_one]
  obtain ⟨hFi, hFp⟩ := hpair F hF
  have hlow : a ≤ ∫ y in D, inner ℝ (F y) (u y) := by
    rw [← mul_one a, ← hkMass, ← integral_const_mul]
    apply integral_mono ((b.integrable_normed (μ := volume)).integrableOn.const_mul a) hFi
    intro y
    change a * k y ≤ inner ℝ (k y • u x) (u y)
    rw [real_inner_smul_left, mul_comm a]
    by_cases hy : y ∈ ball x t
    · exact mul_le_mul_of_nonneg_left (hv hy).le (b.nonneg_normed y)
    · have hz : k y = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [b.tsupport_normed_eq]
        exact fun hz => hy (closedBall_subset_ball hrt hz)
      simp [hz]
  rw [hFnorm] at hFp
  exact (not_le_of_gt ha) (hlow.trans ((le_abs_self _).trans hFp))


private theorem weightIntegrable {Ω : Domain d} [IsFiniteMeasure (surface Ω)]
    {x : Point d} {δ : ℝ} (hδ : 0 < δ) (hx : ∀ y ∈ boundary Ω, δ ≤ dist x y)
    {g : Field d m} (hg : MemLp g ⊤ (surface Ω)) :
    Integrable (fun y => (dist x y) ^ (-(d : ℝ)) * ‖g y‖) (surface Ω) := by
  have hw := memLp_one_iff_integrable.mp
    ((weightTop hδ hx).mono_exponent (show (1 : ℝ≥0∞) ≤ ⊤ from le_top))
  exact hw.mul_of_top_left hg.norm

private theorem weightComparison {Ω : Domain d} {x z : Point d} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ y ∈ boundary Ω, δ ≤ dist x y) (hz : z ∈ ball x (δ / 4))
    {y : Point d} (hy : y ∈ boundary Ω) :
    (dist z y) ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d * (dist x y) ^ (-(d : ℝ)) := by
  have hxy : 0 < dist x y := hδ.trans_le (hx y hy)
  have hdist : dist x y / 2 ≤ dist z y := by
    linarith [dist_triangle x y z, dist_triangle_left x y z, dist_comm x z,
      dist_comm y z, mem_ball.mp hz, hx y hy]
  have h := Real.rpow_le_rpow_of_nonpos (half_pos hxy) hdist (neg_nonpos.mpr (Nat.cast_nonneg d))
  refine h.trans_eq ?_
  rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) dist_nonneg, Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, Real.rpow_natCast]

private theorem shiftedDirichlet {Ω : Domain d} {B : Coeff d m} {u g : Field d m}
    (hu : ClassicalDirichlet Ω B g u) (c : Value m) :
    ClassicalDirichlet Ω B (fun x => g x - c) (fun x => u x - c) := by
  obtain ⟨O, hO, hOU, hsu⟩ := hu.1
  have hflux (i : Fin d) : flux B (fun x => u x - c) i = flux B u i := by
    funext x
    simp only [flux, derivCoord, fderiv_sub_const]
  refine ⟨⟨O, hO, hOU, hsu.sub contDiffOn_const⟩, ?_, fun _ hx => by simp [hu.2.2 hx]⟩
  intro x hx
  simpa only [ellipticOp, hflux] using hu.2.1 hx

private theorem capNormUpper {D : Set (Point d)} {x : Point d} {r a k : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hk : 0 ≤ k)
    (hD : IsOpen D) (hvol : volume (lipCap D x r) ≤ ENNReal.ofReal (a * r ^ d))
    {u : Field d m} (hu : MemLp u 2 (volume.restrict (lipCap D x r)))
    (hpt : ∀ z ∈ lipCap D x r, ‖u z‖ ≤ k) :
    normLp 2 (volume.restrict (lipCap D x r)) u ≤
      k * a ^ (1 / 2 : ℝ) * r ^ ((d : ℝ) / 2) := by
  let U := lipCap D x r
  let μ := volume.restrict U
  have hm : μ.real univ ≤ a * r ^ d := by
    simpa [μ, Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ a * r ^ d)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hfin : IsFiniteMeasure μ :=
    ⟨by dsimp only [μ]; rw [Measure.restrict_apply_univ]; exact hvol.trans_lt ENNReal.ofReal_lt_top⟩
  have hU : MeasurableSet U := hD.measurableSet.inter measurableSet_ball
  have h : eLpNorm u 2 μ ≤ eLpNorm (fun _ : Point d => k) 2 μ :=
    eLpNorm_mono_ae_real hu.aestronglyMeasurable ((ae_restrict_mem hU).mono hpt)
  have h' := ENNReal.toReal_mono (memLp_const k (p := 2) (μ := μ)).eLpNorm_ne_top h
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const' (by norm_num) (by simp),
    Real.norm_of_nonneg hk] at h'
  have hLp : normLp 2 μ u ≤ k * (μ.real univ) ^ (1 / 2 : ℝ) := by
    simpa [μ, normLp, exponent, one_div] using h'
  calc
    _ ≤ _ := hLp
    _ ≤ k * (a * r ^ d) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm (by norm_num)) hk
    _ = _ := by rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le, mul_assoc]; congr 2; ring_nf


private theorem domainProper (Ω : Domain d) (hd : 2 ≤ d) : Ω.interior ≠ univ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  intro h
  exact NormedSpace.unbounded_univ ℝ (Point d) (h ▸ Ω.bounded)

private theorem weightedValue (hoff : LipDirichletOffSource.Stmt)
    (Ω : Domain d) [IsFiniteMeasure (surface Ω)]
    {ell M : ℝ} {A : Coeff d m} (hd : 2 ≤ d) (hA : Elliptic ell A) (hAs : SmoothCoefficients A)
    (hM : 0 ≤ M) (hAb : CoefficientBound (2 * d + 6) M A) :
    ∃ L > 0, ∀ (ε : ℝ), 0 < ε → ∀ {g u : Field d m},
      ClassicalDirichlet Ω (oscillating A ε) g u → ∀ x ∈ Ω.interior,
        ‖u x‖ ≤ L * (∫ y, infDist x (boundary Ω) * (dist x y) ^ (-(d : ℝ)) *
          ‖g y‖ ∂surface Ω) := by
  let D := Ω.interior
  have hclass := reference Ω
  have hproper := domainProper Ω hd
  obtain ⟨hD, _, _, _, hnormal, _⟩ := DomainClassBasic.proof Ω D Ω.normal hd hclass
  obtain ⟨E, hE, off⟩ := hoff Ω hd m ell M hA.1 hM
  let N := 1 + (d : ℝ) * (Real.sqrt m * ((d : ℝ) * m * M))
  let L := N * E
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := mul_pos hN hE
  refine ⟨L, hL, ?_⟩
  intro ε hε g u hu x hx
  let δ := infDist x (boundary Ω)
  let I := ∫ y, δ * (dist x y) ^ (-(d : ℝ)) * ‖g y‖ ∂surface Ω
  obtain ⟨hδ, hxb, _, _, _⟩ := depth hD hproper hx
  change 0 < δ at hδ
  change ball x δ ⊆ D at hxb
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hxy (y : Point d) (hy : y ∈ boundary Ω) : δ ≤ dist x y := infDist_le_dist_of_mem hy
  have hIint : Integrable (fun y => δ * (dist x y) ^ (-(d : ℝ)) * ‖g y‖) (surface Ω) := by
    simpa only [mul_assoc] using (weightIntegrable hδ hxy (compactBounds hu).1).const_mul δ
  have hball : ball x (δ / 4) ⊆ D := (ball_subset_ball (by linarith)).trans hxb
  have huc : ContinuousAt u x := by
    obtain ⟨O, hO, hOD, hsu⟩ := hu.1
    exact hsu.continuousOn.continuousAt (hO.mem_nhds (hOD (subset_closure hx)))
  apply pointFromTests hD (show 0 < δ / 4 by positivity) hball (mul_nonneg hL.le hI) huc
  intro F hF
  obtain ⟨φ, hφ, hφeq, hφz, _, hφp⟩ := off A hA hAs hAb D Ω.normal hclass hproper x ε F hx hε hF
  have hcoef (y : Point d) (i j : Fin d) (α β : Fin m) :
      ‖adjoint (oscillating A ε) y i j α β‖ ≤ M := by
    have b := oscillatingBound hM hAs hAb hε j i β α 0 le_rfl y (mem_univ _)
    simpa [adjoint] using b
  obtain ⟨hi, hp⟩ := greenPair hd hD (oscillatingSmooth hAs ε) hu hφ.1 hφeq hφz
  refine ⟨hi, ?_⟩
  change |∫ y, inner ℝ (F y) (u y) ∂bulk Ω| ≤ L * I * normLp 1 (bulk Ω) F
  rw [hp, abs_neg, ← Real.norm_eq_abs]
  have hnon : 0 ≤ normLp 1 (bulk Ω) F := lpNorm_nonneg
  calc
    _ ≤ ∫ y, (L * normLp 1 (bulk Ω) F) *
        (δ * (dist x y) ^ (-(d : ℝ)) * ‖g y‖) ∂surface Ω := by
      apply norm_integral_le_of_norm_le (hIint.const_mul _)
      filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
        (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))] with y hy
      have hgrad := (hφp y (frontier_subset_closure hy) (hδ.trans_le (hxy y hy))
        ((half_le_self hδ.le).trans (hxy y hy)) (Or.inr rfl)).2
      have hn := (hnormal y hy).1.le
      calc
        _ ≤ ‖conormal (adjoint (oscillating A ε)) (Ω.normal y) φ y‖ * ‖g y‖ :=
          norm_inner_le_norm _ _
        _ ≤ (N * ‖gradVec φ y‖) * ‖g y‖ := by
          gcongr
          refine (conormalBound hM hn (hcoef y) φ).trans ?_
          gcongr
          exact le_add_of_nonneg_left zero_le_one
        _ ≤ (N * (E * δ * (dist x y) ^ (-(d : ℝ)) * normLp 1 (bulk Ω) F)) * ‖g y‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad hN.le) (norm_nonneg _)
        _ = _ := by dsimp [L]; ring
    _ = (L * I) * normLp 1 (bulk Ω) F := by
      rw [integral_const_mul]
      dsimp [I]
      ring

private theorem nearbyValue {Ω : Domain d} [IsFiniteMeasure (surface Ω)]
    {g u : Field d m} {A : Coeff d m} {L : ℝ} (hL : 0 < L)
    (hD : IsOpen Ω.interior) (hproper : Ω.interior ≠ univ)
    (hu : ClassicalDirichlet Ω A g u)
    (weighted : ∀ {g u : Field d m}, ClassicalDirichlet Ω A g u → ∀ x ∈ Ω.interior,
      ‖u x‖ ≤ L * (∫ y, infDist x (boundary Ω) * (dist x y) ^ (-(d : ℝ)) *
        ‖g y‖ ∂surface Ω))
    {x : Point d} (hδ : 0 < infDist x (boundary Ω)) (c : Value m)
    {z : Point d} (hzD : z ∈ Ω.interior)
    (hzδ : z ∈ ball x (infDist x (boundary Ω) / 4)) :
    ‖u z - c‖ ≤ L * (2 * (2 : ℝ) ^ d) * infDist x (boundary Ω) *
      (∫ y, (dist x y) ^ (-(d : ℝ)) * ‖g y - c‖ ∂surface Ω) := by
  let δ := infDist x (boundary Ω)
  let w := fun y : Point d => (dist x y) ^ (-(d : ℝ))
  let I := ∫ y, w y * ‖g y - c‖ ∂surface Ω
  have hxy (y : Point d) (hy : y ∈ boundary Ω) : δ ≤ dist x y := infDist_le_dist_of_mem hy
  have hg := (compactBounds hu).1
  have hIg : Integrable (fun y => w y * ‖g y - c‖) (surface Ω) :=
    weightIntegrable hδ hxy (hg.sub (memLp_const c))
  let δz := infDist z (boundary Ω)
  have hδz : 0 < δz := (depth hD hproper hzD).1
  have hδz₂ : δz ≤ 2 * δ := by
    have htmp := infDist_le_infDist_add_dist (x := z) (y := x) (s := boundary Ω)
    exact htmp.trans (by linarith [mem_ball.mp hzδ])
  have hshift := shiftedDirichlet hu c
  have hi := (weightIntegrable hδz (fun y hy => infDist_le_dist_of_mem hy)
    (compactBounds hshift).1).const_mul δz
  have hcmp : (∫ y, δz * (dist z y) ^ (-(d : ℝ)) * ‖g y - c‖ ∂surface Ω) ≤
      (2 * (2 : ℝ) ^ d * δ) * I := by
    rw [← integral_const_mul]
    apply integral_mono_ae (by simpa only [mul_assoc] using hi) (hIg.const_mul _)
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))] with y hy
    calc
      _ ≤ ((2 * δ) * ((2 : ℝ) ^ d * w y)) * ‖g y - c‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hδz₂ (weightComparison hδ hxy hzδ hy)
          (by positivity) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  exact (weighted hshift z hzD).trans
    ((mul_le_mul_of_nonneg_left hcmp hL.le).trans_eq (by ring))

private theorem gradientFromValue (hpatch : LipPatchLipschitz.Stmt)
    (Ω : Domain d) [IsFiniteMeasure (surface Ω)] {ell M L : ℝ} {A : Coeff d m}
    (hd : 2 ≤ d) (hA : Elliptic ell A) (hAs : SmoothCoefficients A) (hM : 0 ≤ M)
    (hAb : CoefficientBound (2 * d + 6) M A) (hL : 0 < L)
    (weighted : ∀ (ε : ℝ), 0 < ε → ∀ {g u : Field d m},
      ClassicalDirichlet Ω (oscillating A ε) g u → ∀ x ∈ Ω.interior,
        ‖u x‖ ≤ L * (∫ y, infDist x (boundary Ω) * (dist x y) ^ (-(d : ℝ)) *
          ‖g y‖ ∂surface Ω)) :
    ∃ G > 0, ∀ (ε : ℝ) (g u : Field d m), 0 < ε →
      ClassicalDirichlet Ω (oscillating A ε) g u → ∀ x ∈ Ω.interior, ∀ c : Value m,
        Integrable (fun y => (dist x y) ^ (-(d : ℝ)) * ‖g y - c‖) (surface Ω) ∧
        ‖gradVec u x‖ ≤ G * (∫ y, (dist x y) ^ (-(d : ℝ)) * ‖g y - c‖ ∂surface Ω) := by
  let D := Ω.interior
  have hclass := reference Ω
  have hD := (DomainClassBasic.proof Ω D Ω.normal hd hclass).1
  have hproper := domainProper Ω hd
  obtain ⟨B, hB, patch⟩ := hpatch Ω hd m ell M hA.1 hM
  obtain ⟨_, _, W, hW, hvol⟩ := DomainCapVolume.proof Ω hd
  obtain ⟨R, hR, hΩR⟩ := Ω.bounded.subset_ball_lt 1 (0 : Point d)
  let τ := 1 / (4 * (1 + 2 * R))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₄ : τ ≤ 1 / 4 := by
    dsimp [τ]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  let G := B * W ^ (1 / 2 : ℝ) * (L * (2 * (2 : ℝ) ^ d)) / τ
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro ε g u hε hu x hx c
  let δ := infDist x (boundary Ω)
  let w := fun y : Point d => (dist x y) ^ (-(d : ℝ))
  obtain ⟨hδ, hxb, q, hq, hxq⟩ := depth hD hproper hx
  change 0 < δ at hδ
  change ball x δ ⊆ D at hxb
  change dist x q = δ at hxq
  have hxy (y : Point d) (hy : y ∈ boundary Ω) : δ ≤ dist x y := infDist_le_dist_of_mem hy
  have hg := (compactBounds hu).1
  let I := ∫ y, w y * ‖g y - c‖ ∂surface Ω
  have hI₀ : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hIg : Integrable (fun y => w y * ‖g y - c‖) (surface Ω) :=
    weightIntegrable hδ hxy (hg.sub (memLp_const c))
  refine ⟨hIg, ?_⟩
  let b := τ * δ
  have hb : 0 < b := mul_pos hτ hδ
  have hbd : b ≤ δ / 4 := by
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_right hτ₄ hδ.le]
  have hball : ball x b ⊆ D := (ball_subset_ball (by linarith)).trans hxb
  have hb₁ : b ≤ 1 := by
    have hqR : q ∈ closedBall (0 : Point d) R :=
      closure_minimal (hΩR.trans ball_subset_closedBall) isClosed_closedBall
        (frontier_subset_closure hq)
    have hδR : δ ≤ 2 * R := by
      have h₁ := mem_ball.mp (hΩR hx)
      have h₂ := mem_closedBall.mp hqR
      linarith [dist_triangle_right x q (0 : Point d)]
    change (1 / (4 * (1 + 2 * R))) * δ ≤ 1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hbR : LipRadius D b := ⟨hb, Or.inl hb₁⟩
  have hbdry : frontier D ∩ ball x b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hfront : y ∉ interior D := hy.1.2
    rw [hD.interior_eq] at hfront
    exact hfront (hball hy.2)
  have hp : ConstantPatch .dirichlet D Ω.normal x b (oscillating A ε) 0 u := by
    obtain ⟨O, hO, hDO, hsu⟩ := hu.1
    refine ⟨⟨O, hO, (closure_mono inter_subset_left).trans hDO, hsu⟩,
      hu.2.1.mono inter_subset_left, ?_⟩
    change EqOn u 0 (frontier D ∩ ball x b)
    rw [hbdry]
    exact eqOn_empty _ _
  obtain ⟨hu₂, hpointLip⟩ := (patch A hA hAs hAb D Ω.normal hclass .dirichlet x b ε 0 u
    (subset_closure hx) hbR hε hp).2.2 c (fun _ h => (h hball).elim)
  have hpt (z : Point d) (hz : z ∈ lipCap D x b) :
      ‖u z - c‖ ≤ L * (2 * (2 : ℝ) ^ d) * δ * I :=
    nearbyValue hL hD hproper hu (weighted ε hε) hδ c hz.1
      (ball_subset_ball hbd hz.2)
  have hvolb : volume (lipCap D x b) ≤ ENNReal.ofReal (W * b ^ d) :=
    (hvol D Ω.normal hclass x (subset_closure hx) b hb (Or.inl (hb₁.trans (by norm_num)))).2
  have hpt₀ : 0 ≤ L * (2 * (2 : ℝ) ^ d) * δ * I :=
    mul_nonneg (mul_nonneg (mul_nonneg hL.le (by positivity)) hδ.le) hI₀
  have hbound := capNormUpper hb hW hpt₀ hD hvolb hu₂ hpt
  have hgrad := hpointLip x ⟨subset_closure hx, mem_ball_self (half_pos hb)⟩
  simp only [norm_zero, mul_zero, add_zero] at hgrad
  calc
    _ ≤ B * (b ^ (-1 - (d : ℝ) / 2) *
        normLp 2 (volume.restrict (lipCap D x b)) (fun y => u y - c)) := hgrad
    _ ≤ B * (b ^ (-1 - (d : ℝ) / 2) *
        (L * (2 * (2 : ℝ) ^ d) * δ * I * W ^ (1 / 2 : ℝ) * b ^ ((d : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hb.le _)) hB.le
    _ = G * I := by
      have hpow : b ^ (-1 - (d : ℝ) / 2) * b ^ ((d : ℝ) / 2) = b⁻¹ := by
        rw [← Real.rpow_add hb, sub_add_cancel, Real.rpow_neg_one]
      calc
        _ = B * W ^ (1 / 2 : ℝ) * (L * (2 * (2 : ℝ) ^ d)) * I *
            (δ * (b ^ (-1 - (d : ℝ) / 2) * b ^ ((d : ℝ) / 2))) := by ring
        _ = _ := by
          rw [hpow]
          have hcancel : δ * b⁻¹ = τ⁻¹ := by dsimp [b]; field_simp
          rw [hcancel]
          dsimp [G]
          ring

private theorem boundaryOfAdjoint (hoff : LipDirichletOffSource.Stmt)
    (hpatch : LipPatchLipschitz.Stmt) :
    LipDirichletBoundary.Stmt := by
  intro d m Ω ell A hd hA hAs
  let : IsFiniteMeasure (surface Ω) := finiteSurface Ω hd
  let D := Ω.interior
  have hclass := reference Ω
  have hD := (DomainClassBasic.proof Ω D Ω.normal hd hclass).1
  have hproper := domainProper Ω hd
  obtain ⟨M, hM, hAb⟩ := finiteCoefficient hAs (2 * d + 6)
  obtain ⟨L, hL, weighted⟩ := weightedValue hoff Ω hd hA hAs hM hAb
  obtain ⟨S, hS, hsur⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨G, hG, grad⟩ := gradientFromValue hpatch Ω hd hA hAs hM hAb hL weighted
  let J := 2 * S * (2 : ℝ) ^ (d - 1)
  let C := J + L + L * J + G
  have hJ : 0 < J := by dsimp [J]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hJc : J ≤ C := by dsimp [C]; linarith [mul_nonneg hL.le hJ.le]
  have hLc : L ≤ C := by dsimp [C]; linarith [mul_nonneg hL.le hJ.le]
  have hLJc : L * J ≤ C := by dsimp [C]; linarith
  have hGc : G ≤ C := by dsimp [C]; linarith [mul_nonneg hL.le hJ.le]
  refine ⟨C, hC, ?_⟩
  intro ε g u hε hu
  obtain ⟨hg, hub⟩ := compactBounds hu
  refine ⟨hg, hub, ?_⟩
  intro x hx δ w
  have hδ : 0 < δ := (depth hD hproper hx).1
  have hxy (y : Point d) (hy : y ∈ boundary Ω) : δ ≤ dist x y := infDist_le_dist_of_mem hy
  have hMass := dyadicMass Ω hd S hS (hsur D Ω.normal hclass) hδ hxy
  have hgi : Integrable (fun y => δ * w y * ‖g y‖) (surface Ω) := by
    simpa only [mul_assoc] using (weightIntegrable hδ hxy hg).const_mul δ
  have hi₀ : 0 ≤ ∫ y, δ * w y * ‖g y‖ ∂surface Ω := integral_nonneg fun _ => by positivity
  have hval := weighted ε hε hu x hx
  refine ⟨hMass.1, hMass.2.trans hJc, hgi,
    hval.trans (mul_le_mul_of_nonneg_right hLc hi₀), ?_, ?_⟩
  · have hae := ae_le_lpNorm_exponent_top hg
    have hi' : (∫ y, δ * w y * ‖g y‖ ∂surface Ω) ≤ J * lpNorm g ⊤ (surface Ω) := by
      calc
        _ ≤ ∫ y, δ * w y * lpNorm g ⊤ (surface Ω) ∂surface Ω := by
          apply integral_mono_ae hgi (hMass.1.mul_const _)
          filter_upwards [hae] with y hy
          exact mul_le_mul_of_nonneg_left hy (by positivity)
        _ = (∫ y, δ * w y ∂surface Ω) * lpNorm g ⊤ (surface Ω) := integral_mul_const _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hMass.2 lpNorm_nonneg
    exact hval.trans ((mul_le_mul_of_nonneg_left hi' hL.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLJc lpNorm_nonneg))
  · intro c
    obtain ⟨hint, hgrad⟩ := grad ε g u hε hu x hx c
    exact ⟨hint, hgrad.trans (mul_le_mul_of_nonneg_right hGc (integral_nonneg fun _ => by positivity))⟩

end DirichletDual

/-- The weighted Dirichlet boundary estimates and their uniform supremum consequence. -/
public theorem LipDirichletBoundary.of_inputs
    (hpatch : LipPatchLipschitz.Stmt)
    (hsmooth : SmoothEnergySolution.Stmt) :
    LipDirichletBoundary.Stmt :=
  DirichletDual.boundaryOfAdjoint (LipDirichletOffSource.of_inputs hpatch hsmooth) hpatch

end BoundaryLayers
