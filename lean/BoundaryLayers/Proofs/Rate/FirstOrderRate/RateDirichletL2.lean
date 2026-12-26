/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Convergence
public import BoundaryLayers.Statements.Rate.BoundaryAverage
public import BoundaryLayers.Statements.Data.Regularity
public import BoundaryLayers.Statements.Data.Surface
public import BoundaryLayers.Statements.Bdry.Duality
public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Solvability
public import BoundaryLayers.Statements.Rate.Problems
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Cell.FirstFlux.Main
import BoundaryLayers.Proofs.Dio.BoundaryCoverAndCutoffs.Main
import BoundaryLayers.Proofs.Rate.LocalizedDuality.RateCollarError
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Rate.LocalizedDuality.RateOffCollarDual
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Assembly of the first-order Dirichlet estimate, SZ16 L331–355 and PROOF §6.4. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers
namespace FirstOrderRate

variable {d m : ℕ}

public theorem expTwo : exponent 2 = 2 := by norm_num [exponent]

public theorem bulkFinite (Ω : Domain d) : IsFiniteMeasure (bulk Ω) :=
  ⟨by simpa [bulk] using Ω.bounded.measure_lt_top (μ := volume)⟩

public theorem datumWeaken {ι : Type*} [Fintype ι]
    {Ω : Domain d} {g : BoundaryInput d ι} {k l : ℕ} {B D : ℝ}
    (h : RateDatumBound Ω k g B) (hl : l ≤ k) (hBD : B ≤ D) :
    RateDatumBound Ω l g D :=
  ⟨h.1.trans hBD, fun x hx θ =>
    ⟨(h.2 x hx θ).1.trans hBD, fun j hj => ((h.2 x hx θ).2 j (hj.trans hl)).trans hBD⟩⟩

public theorem datumValue {ι : Type*} [Fintype ι]
    {Ω : Domain d} {g : BoundaryInput d ι} {k : ℕ} {B : ℝ}
    (h : RateDatumBound Ω k g B) {x : Point d} (hx : x ∈ boundary Ω) (θ : Point d) :
    ‖g (x, θ)‖ ≤ B := by
  simpa using (h.2 x hx θ).2 0 (Nat.zero_le k)

public theorem diagonalSmooth {ι : Type*} [Fintype ι] {g : BoundaryInput d ι}
    (h : SmoothDatum g) (ε : ℝ) : ContDiff ℝ ∞ (diagonalDatum g ε) :=
  h.1.comp (contDiff_id.prodMk (contDiff_id.const_smul ε⁻¹))

public theorem l2Square {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (h : AEStronglyMeasurable f μ) :
    normLp 2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [normLp, expTwo, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

public theorem normTwoBound {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    LpBound 2 μ f (Real.sqrt (μ.real univ) * B) := by
  have hm := MemLp.of_bound (p := (2 : ℝ≥0∞)) hf B hb
  have hi := hm.integrable_norm_rpow (by norm_num) (by simp)
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) μ := by simpa [Real.rpow_two] using hi
  have hs := integral_mono_ae hsq (integrable_const (B ^ 2))
    (hb.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx (2 : ℕ))
  refine ⟨by simpa only [expTwo] using hm, ?_⟩
  apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
  change normLp 2 μ f ^ 2 ≤ _
  rw [l2Square hf, mul_pow, Real.sq_sqrt (by positivity)]
  simpa [mul_comm] using hs

public theorem logFactor (Ω : Domain d) (x : Point d) :
    1 ≤ 1 + Real.log (2 + (bdryDepth Ω x)⁻¹) := by
  have h : 0 ≤ bdryDepth Ω x := Metric.infDist_nonneg
  have hi : 0 ≤ (bdryDepth Ω x)⁻¹ := inv_nonneg.mpr h
  have := Real.log_nonneg (show 1 ≤ 2 + (bdryDepth Ω x)⁻¹ by linarith)
  linarith

public theorem logAbsorb (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ L > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      Real.sqrt ε * ((bdryLog ε) ^ 2 + 1) ≤ L * ε ^ (lowDimensionalBase d - σ) := by
  let t := σ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let K := 3 ^ t / t
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 2 + 1, by positivity, fun ε hε => ?_⟩
  have hεpos := hε.1
  have hle : 2 + ε⁻¹ ≤ 3 * ε⁻¹ := by
    have := (one_le_inv₀ hε.1).mpr hε.2
    linarith
  have hlog : bdryLog ε ≤ K * ε ^ (-t) := by
    unfold bdryLog
    calc
      _ ≤ Real.log (3 * ε⁻¹) := Real.log_le_log (by positivity) hle
      _ ≤ (3 * ε⁻¹) ^ t / t := Real.log_le_rpow_div (by positivity) ht
      _ = K * ε ^ (-t) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
          Real.inv_rpow hε.1.le, Real.rpow_neg hε.1.le]
        dsimp [K]
        ring
  have hlog₀ : 0 ≤ bdryLog ε := Real.log_nonneg (by have := inv_nonneg.mpr hε.1.le; linarith)
  have hsq := pow_le_pow_left₀ hlog₀ hlog (2 : ℕ)
  have hpow : (K * ε ^ (-t)) ^ 2 = K ^ 2 * ε ^ (-σ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hε.1.le]
    congr 2
    push_cast
    dsimp [t]
    ring
  rw [hpow] at hsq
  have hlarge : 1 ≤ ε ^ (-σ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (show -σ ≤ 0 by linarith)
  have hbase : lowDimensionalBase d ≤ 1 / 2 := by
    unfold lowDimensionalBase
    split <;> norm_num
  calc
    _ ≤ Real.sqrt ε * ((K ^ 2 + 1) * ε ^ (-σ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ = (K ^ 2 + 1) * ε ^ (1 / 2 - σ) := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hε.1]
      congr 2
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith)) (by positivity)

public theorem internalLoss {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 4 * δ ≤ σ := by
  refine ⟨min (σ / 8) (1 / 8), lt_min (by positivity) (by norm_num), ?_, ?_⟩
  · linarith [min_le_right (σ / 8) (1 / 8 : ℝ)]
  · linarith [min_le_left (σ / 8) (1 / 8 : ℝ)]

public theorem aeBoundary (Ω : Domain d) : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

public theorem finiteSurface (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨C, _, hC⟩ := DomainSurfaceBall.proof Ω hd
  obtain ⟨r, hr, hcover⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  have hae : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    aeBoundary Ω
  have hball : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 r :=
    hae.mono fun x hx _ => hcover hx
  exact ⟨(measure_mono_ae hball).trans_lt
    ((hC Ω.interior Ω.normal (Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩)
      0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

public theorem domainOpen (Ω : Domain d) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, hΩ, _⟩ := Ω.definingFunction
  rw [hΩ]
  exact isOpen_lt hρ.continuous continuous_const

public theorem smoothBulkL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Domain d} {f : Point d → E} (hf : SmoothNear (closure Ω.interior) f) :
    MemLp f 2 (bulk Ω) := by
  obtain ⟨U, _, hU, hf⟩ := hf
  have hc := hf.continuousOn.mono hU
  have hK := Ω.bounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict (closure Ω.interior)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.norm
  exact (MemLp.of_bound (p := 2) (hc.aestronglyMeasurable isClosed_closure.measurableSet)
    M ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx =>
      hM (mem_image_of_mem _ hx))).mono_measure (Measure.restrict_mono subset_closure le_rfl)

public theorem smoothNearOfGlobal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : ContDiff ℝ ∞ f) : SmoothNear S f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

public theorem solveTest (hsolve : BoundedSmoothSolve.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {A : Coeff d m} {ell : ℝ}
    (hE : Elliptic ell A)
    (hA : ∀ i j α β, ContDiff ℝ ∞ (fun x => A x i j α β)) :
    ∀ (bc : BoundaryCondition) (F : Field d m), SmoothNear (closure Ω.interior) F →
      (bc = .conormal → (∫ x, F x ∂bulk Ω) = 0) →
      ∃ φ, BdryTestSolution Ω bc A F φ := by
  classical
  have hK : IsCompact (closure Ω.interior) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure
  let f (a : Fin d × Fin d × Fin m × Fin m) (x : Point d) :=
    ‖A x a.1 a.2.1 a.2.2.1 a.2.2.2‖
  choose b hb using fun a => hK.bddAbove_image
    ((hA a.1 a.2.1 a.2.2.1 a.2.2.2).continuous.norm.continuousOn :
      ContinuousOn (f a) (closure Ω.interior))
  obtain ⟨M, hM⟩ := (Set.finite_range b).bddAbove
  have hbound : ScaledCoeffBound 0 1 Ω.interior (max M 0) A := by
    intro i j α β k hk x hx
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    have h := (hb (i,j,α,β) (mem_image_of_mem _ (subset_closure hx))).trans
      ((hM ⟨(i,j,α,β), rfl⟩).trans (le_max_left M 0))
    simpa [f] using h
  obtain ⟨_, _, solve⟩ := hsolve Ω ell (max M 0) hd hE.1 (le_max_right _ _)
  intro bc F hF hcomp
  have hz : SmoothNear (closure Ω.interior) (0 : Field d m) :=
    smoothNearOfGlobal contDiff_const
  obtain ⟨φ, hφ, heq, hbc, hmean, _⟩ :=
    solve A bc F 0 hE (fun i j α β => smoothNearOfGlobal (hA i j α β)) hbound
      hF (by cases bc <;> exact smoothNearOfGlobal contDiff_const)
      (fun h => by simpa using hcomp h)
  exact ⟨φ, hφ, heq, hbc, hmean⟩

public theorem adjointPotential {A : Coeff d m} {H : Tensor d m} {χ χstar : Corrector d m}
    (hA : SmoothCoefficients A) (hc : HasCells A χ χstar H) :
    ∃ Φ, HasFluxPotential (adjoint A) (fun i j => (H j i).transpose) χstar Φ := by
  obtain ⟨_, _, hflux⟩ := CellFluxPotential.proof d m
  have hAs : SmoothCoefficients (adjoint A) :=
    (CellAdjointCoefficients.proof d m 1 A).2.1 hA
  obtain ⟨Φ, hΦ, _⟩ := hflux (adjoint A) χstar hAs hc.2.1
  have he := congrFun hc.2.2.2.2.2.2.2.1 (0 : Point d)
  change effective (adjoint A) χstar = (fun i j => (H j i).transpose) at he
  exact ⟨Φ, he ▸ hΦ⟩

public theorem closeRate (Ω : Domain d) (hd : 2 ≤ d) {V δ σ ρ K L : ℝ}
    (hV : 0 < V) (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hδσ : 4 * δ ≤ σ)
    (hρ : 0 < ρ) (hK : 0 < K) (hL : 0 < L) :
    ∃ C > 0, ∀ (ε : ℝ) (_hε : ε ∈ Ioc (0 : ℝ) 1) (B : ℝ) (u : Field d m),
      0 ≤ B → MemLp u 2 (bulk Ω) →
      (∀ᵐ x ∂bulk Ω, ‖u x‖ ≤ L * B * (1 + Real.log (2 + (bdryDepth Ω x)⁻¹))) →
      (ε ≤ ρ → ∃ (S : Finset (Point d)) (a : Point d → ℝ) (p : Point d → Point d),
        (∀ x ∈ S, 0 < a x) ∧
        MeasurableSet (dioCollar Ω S a p) ∧
        volume (dioCollar Ω S a p) ≤
          ENNReal.ofReal (V * ε ^ (1 - δ) * (1 + |Real.log (ε ^ (1 - δ))|)) ∧
        ∀ F : Field d m, ContDiff ℝ ∞ F → HasCompactSupport F →
          tsupport F ⊆ rateTestRegion Ω S a p →
          Integrable (fun x => inner ℝ (u x) (F x)) (bulk Ω) ∧
          |(∫ x, inner ℝ (u x) (F x) ∂bulk Ω)| ≤
            K * ε ^ (lowDimensionalBase d - σ) * B * normLp 2 (bulk Ω) F) →
      LpBound 2 (bulk Ω) u (C * ε ^ (lowDimensionalBase d - σ) * B) := by
  obtain ⟨Cc, hCc, collar⟩ := RateCollarError.proof (m := m) Ω V δ σ hd hV hδ hδ' hδσ
  let M := (volume (Ω.interior : Set (Point d))).toReal + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨Cg, hCg, global⟩ := RateCollarError.proof (m := m) Ω M δ σ hd hM hδ hδ' hδσ
  let b := lowDimensionalBase d - σ
  let R := (min ρ 1) ^ max b 0
  have hR : 0 < R := Real.rpow_pos_of_pos (lt_min hρ zero_lt_one) _
  refine ⟨K + Cc * L + Cg * L / R, by positivity, ?_⟩
  intro ε hε B u hB hu hlog hlocal
  have hεpos := hε.1
  refine ⟨by simpa only [expTwo] using hu, ?_⟩
  by_cases hs : ε ≤ ρ
  · obtain ⟨S, a, p, ha, hmeas, hvol, hpair⟩ := hlocal hs
    let Γ := dioCollar Ω S a p
    have hΓ : Γ ⊆ Ω.interior := inter_subset_left
    obtain ⟨_, hbad⟩ := collar Γ ε (L * B) u hmeas hΓ hε (by positivity)
      hvol hu.aestronglyMeasurable hlog
    obtain ⟨_, hgood⟩ := RateOffCollarDual.proof Ω S a p u (K * ε ^ b * B) hd ha
      (by positivity) hu hpair
    have hnorm := hu.integrable_norm_rpow (by norm_num) (by simp)
    have hint : Integrable (fun x => ‖u x‖ ^ 2) (bulk Ω) :=
      by simpa [Real.rpow_two] using hnorm
    have hsplit : normLp 2 (bulk Ω) u ≤
        normLp 2 (volume.restrict Γ) u + normLp 2 (volume.restrict (Ω.interior \ Γ)) u := by
      have hμ₁ := Measure.restrict_mono hΓ (le_refl (volume : Measure (Point d)))
      have hμ₂ : volume.restrict (Ω.interior \ Γ) ≤ bulk Ω :=
        Measure.restrict_mono sdiff_subset le_rfl
      have hmeas₂ := (domainOpen Ω).measurableSet.diff hmeas
      have hdis : Disjoint Γ (Ω.interior \ Γ) := disjoint_sdiff_right
      have he : Γ ∪ (Ω.interior \ Γ) = Ω.interior := by
        rw [union_comm, sdiff_union_of_subset hΓ]
      have hμ : bulk Ω = volume.restrict Γ + volume.restrict (Ω.interior \ Γ) := by
        exact (congrArg volume.restrict he).symm.trans (Measure.restrict_union hdis hmeas₂)
      apply (sq_le_sq₀ lpNorm_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)).mp
      change normLp 2 (bulk Ω) u ^ 2 ≤
        (normLp 2 (volume.restrict Γ) u + normLp 2 (volume.restrict (Ω.interior \ Γ)) u) ^ 2
      rw [l2Square hu.aestronglyMeasurable, add_sq,
        l2Square (hu.aestronglyMeasurable.mono_measure hμ₁),
        l2Square (hu.aestronglyMeasurable.mono_measure hμ₂), hμ,
        integral_add_measure (hint.mono_measure hμ₁) (hint.mono_measure hμ₂)]
      gcongr
      exact le_add_of_nonneg_right (show 0 ≤
        2 * normLp 2 (volume.restrict Γ) u *
          normLp 2 (volume.restrict (Ω.interior \ Γ)) u from
        mul_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg) lpNorm_nonneg)
    calc
      _ ≤ _ := hsplit
      _ ≤ Cc * ε ^ b * (L * B) + K * ε ^ b * B := add_le_add hbad hgood
      _ ≤ (K + Cc * L + Cg * L / R) * ε ^ b * B := by
        have h := mul_nonneg (mul_nonneg (show 0 ≤ Cg * L / R by positivity)
          (Real.rpow_nonneg hεpos.le b)) hB
        linarith
  · have hv : volume Ω.interior ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal Ω.bounded.measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
    obtain ⟨_, hwhole⟩ := global Ω.interior 1 (L * B) u (domainOpen Ω).measurableSet
      Subset.rfl (by norm_num) (by positivity) (by simpa using hv) hu.aestronglyMeasurable hlog
    have hRε : R ≤ ε ^ b := calc
      _ ≤ ε ^ max b 0 := Real.rpow_le_rpow (by positivity)
        (lt_of_le_of_lt (min_le_left _ _) (lt_of_not_ge hs)).le (le_max_right _ _)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hεpos hε.2 (le_max_left _ _)
    calc
      _ ≤ Cg * (L * B) := by simpa [bulk] using hwhole
      _ = (Cg * L / R) * R * B := by field_simp
      _ ≤ (Cg * L / R) * ε ^ b * B := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [mul_nonneg hCc.le hL.le]) (Real.rpow_nonneg hεpos.le b)) hB

public theorem rmsBound {ι : Type} [Fintype ι] (hsize : DataInputSizes.Stmt)
    (Ω : Domain d) (hd : 2 ≤ d) {g : BoundaryInput d ι} {k : ℕ} {B : ℝ}
    (hg : SmoothDatum g) (hB : RateDatumBound Ω k g B) :
    rmsC1 Ω g ≤ (1 + 2 * Real.sqrt (Fintype.card (ι × Fin d))) * B := by
  obtain ⟨hsizes, _, _, _, _, _, hrms⟩ := hsize Ω hd g hg
  refine hrms.trans (csSup_le ?_ ?_)
  · refine ⟨c1Size Ω g 0, 0, ?_, rfl⟩
    intro i
    simp [PiLp.zero_apply]
  · rintro _ ⟨θ, hθ, rfl⟩
    have hval : sSup (boundaryValues Ω g θ) ≤ B := by
      apply csSup_le (hsizes.1.image _)
      rintro _ ⟨x, hx, rfl⟩
      exact datumValue hB hx θ
    have hderiv :
        sSup (boundaryDerivativeValues Ω g θ) ≤
          Real.sqrt (Fintype.card (ι × Fin d)) * (2 * B) := by
      apply csSup_le (hsizes.1.image _)
      rintro _ ⟨x, hx, rfl⟩
      have hnormal : ‖Ω.normal x‖ = 1 := by
        obtain ⟨_, _, _, h⟩ := Ω.definingFunction
        exact (h x hx).2.1
      have hproj (i : Fin d) : ‖project (Ω.normal x) (basis i)‖ ≤ 2 := by
        have hbasis : ‖basis i‖ = 1 := by simp [basis, EuclideanSpace.single, PiLp.norm_single]
        have hi := abs_real_inner_le_norm (Ω.normal x) (basis i)
        rw [hnormal, hbasis, mul_one] at hi
        unfold project
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, hnormal, hbasis, Real.norm_eq_abs, mul_one]
        linarith
      have hc (i : ι × Fin d) :
          ‖(fderiv ℝ (fun z => g (z, θ)) x (project (Ω.normal x) (basis i.2))) i.1‖ ≤ 2 * B :=
        (PiLp.norm_apply_le _ _).trans
          (((fderiv ℝ (fun z => g (z, θ)) x).le_opNorm _).trans
            (by nlinarith [mul_le_mul (hB.2 x hx θ).1 (hproj i.2) (norm_nonneg _) hB.1]))
      apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤
        Real.sqrt (Fintype.card (ι × Fin d)) * (2 * B) from
          mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hB.1))).mp
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
      calc
        _ ≤ ∑ _i : ι × Fin d, (2 * B) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            simpa [Real.norm_eq_abs, sq_abs, vec] using
              pow_le_pow_left₀ (norm_nonneg _) (hc i) (2 : ℕ)
        _ = _ := by simp [nsmul_eq_mul]
    unfold c1Size
    nlinarith

open Classical in
public theorem envelopeBudget {Ω : Domain d} {H : Tensor d m}
    {ε δ a W : ℝ} {B : ℕ} {J : ℕ → ℝ}
    {P : DioCoverData Ω univ (ε ^ (1 - δ)) a} {ψ : Point d → Point d → ℝ}
    {bc : BoundaryCondition} {F φ : Field d m}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (ht : tsupport F ⊆ rateTestRegion Ω P.centers P.scale P.tangentPoint)
    (hφ : BdryTestSolution Ω bc (adjoint (fun _ => H)) (rateAdjointSource Ω bc F) φ)
    (hpart : ∀ y ∈ boundary Ω, (∑ x ∈ P.centers, ψ x y) = 1)
    (hψ : ∀ x ∈ P.centers, ContDiff ℝ ∞ (ψ x) ∧ HasCompactSupport (ψ x) ∧
      tsupport (ψ x) ⊆ Metric.ball x (P.scale x / 20) ∧
      (∀ y, ψ x y ∈ Icc (0 : ℝ) 1) ∧
      ∀ (j : ℕ) (y : Point d), P.scale x ^ j * ‖iteratedFDeriv ℝ j (ψ x) y‖ ≤ J j)
    (hov : ∀ z, (P.centers.filter fun x => z ∈ Metric.ball x (P.scale x / 5)).card ≤ B)
    (hmom : (∑ x ∈ P.centers, ratePatchWeight ε (P.scale x) ^ 2 * P.scale x ^ (d - 1)) ≤
      W * ε ^ (min 1 ((d - 1 : ℕ) / (2 : ℝ)) - 3 * δ)) :
    RateBoundaryTests Ω H bc F φ ε δ a W B J P ψ :=
  ⟨hF, hc, ht, hφ, hpart, fun x hx => ⟨(hψ x hx).1, (hψ x hx).2.2⟩, hov, hmom⟩

public theorem pairSub {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {u v F : X → E}
    (hu : Integrable (fun x => inner ℝ (u x) (F x)) μ)
    (hv : Integrable (fun x => inner ℝ (v x) (F x)) μ) :
    Integrable (fun x => inner ℝ ((u - v) x) (F x)) μ ∧
    (∫ x, inner ℝ ((u - v) x) (F x) ∂μ) =
      (∫ x, inner ℝ (u x) (F x) ∂μ) - ∫ x, inner ℝ (v x) (F x) ∂μ := by
  simp_rw [Pi.sub_apply, inner_sub_left]
  exact ⟨hu.sub hv, integral_sub hu hv⟩

end FirstOrderRate

open FirstOrderRate in
public theorem RateDirichletL2.of_inputs
    (hsolve : BoundedSmoothSolve.Stmt) (hcorrector : BdryCorrectorExists.Stmt)
    (herror : BdryDirichletDualityError.Stmt) (haverage : RateAverageDirichlet.Stmt)
    (hholder : DataQuantitativeHolder.Stmt) (hsize : DataInputSizes.Stmt)
    (hsup : RateDirichletSup.Stmt) : RateDirichletL2.Stmt := by
  classical
  intro d m Ω A H ell χ χstar hd hm hE hA hcells σ hσ
  let : IsFiniteMeasure (bulk Ω) := bulkFinite Ω
  let : IsFiniteMeasure (surface Ω) := finiteSurface Ω hd
  obtain ⟨δ, hδ, hδmax, hδσ⟩ := internalLoss hσ
  obtain ⟨a, V, W, n, J, ha, hV, hW, hn, hJ, cover⟩ := DioRateCover.proof hd Ω δ hδ hδmax
  obtain ⟨ell₀, _, hE₀, _⟩ := hcells.2.2.2.2.2.2.2.2
  let Hstar : Tensor d m := fun i j => (H j i).transpose
  have hHA : Elliptic ell₀ (fun _ : Point d => Hstar) :=
    (CellAdjointCoefficients.proof d m ell₀ (fun _ => H)).1 hE₀
  obtain ⟨hEA, hAA, _⟩ := CellAdjointCoefficients.proof d m ell A
  obtain ⟨Φ, hΦ⟩ := adjointPotential hA hcells
  obtain ⟨k, α, ρ, Ca, hα, hα', hρ, _, hCa, average⟩ :=
    haverage Ω A H ell δ σ a W n J χ χstar hd hm hE hA hcells hσ hδ hδmax hδσ ha hW hn hJ
  obtain ⟨Cd, hCd, dual⟩ := herror Ω A H ell ell₀ χstar Φ hd hE hE₀ hA hcells.2.1 hΦ
  obtain ⟨Cs, hCs, supBound⟩ := hsup Ω A H ell χ χstar hd hm hE hA hcells
  obtain ⟨Ch, hCh, holder, _⟩ := hholder d m hd hm Ω ell A χ χstar H hE hA hcells
  obtain ⟨L, hL, absorb⟩ := logAbsorb d hσ
  let R := max 1 (Ch α * (1 + 2 * Real.sqrt (Fintype.card (Fin m × Fin d))))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S := Real.sqrt ((surface Ω).real univ)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨C, hC, close⟩ := closeRate (m := m) Ω hd hV hδ hδmax hδσ hρ
    (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hCd.le hS) hL.le) (mul_pos hCa hR)) (show 0 < 2 * Cs by positivity)
  refine ⟨k, C, hC, ?_⟩
  intro g B gbar hg hB hdata ε hε u u₀ hu hu₀
  have hεpos := hε.1
  obtain ⟨h₀, hmic⟩ := supBound g B gbar u₀ hg
    (datumWeaken hB (Nat.zero_le _) le_rfl) hdata hu₀
  obtain ⟨huTop, hU⟩ := hmic ε u hεpos hu
  have hu₀Top := hu₀.2.1
  apply close ε hε B (u - u₀) hB.1
    ((huTop.mono_exponent (p := 2) le_top).sub (hu₀Top.mono_exponent le_top))
  · filter_upwards [ae_le_lpNorm_exponent_top huTop, ae_le_lpNorm_exponent_top hu₀Top]
      with x hx hy
    calc
      ‖(u - u₀) x‖ ≤ ‖u x‖ + ‖u₀ x‖ := norm_sub_le _ _
      _ ≤ (2 * Cs) * B := by linarith
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by positivity) hB.1) (logFactor Ω x)
  intro hερ
  obtain ⟨P, ψ, ⟨N, _, hN, hpart⟩, hψ, _, hov, hmeas, hvol, hmom⟩ :=
    cover univ (Eventually.of_forall fun _ => mem_univ _) ε hεpos hε.2
  refine ⟨P.centers, P.scale, P.tangentPoint,
    fun x _ => (Real.rpow_pos_of_pos hεpos _).trans_le (P.lower x), hmeas, hvol, ?_⟩
  obtain ⟨U, hU⟩ := hcorrector Ω (adjoint A) ell χstar Hstar hd (hEA hE) (hAA hA)
    hcells.2.1 ε hεpos hε.2 .dirichlet
  obtain ⟨gcont, hae, hevery, hh⟩ := holder g gbar hg hdata
  have hRbudget : B ≤ R * B := le_mul_of_one_le_left hB.1 (le_max_left _ _)
  have hmod : ∀ᵐ x ∂surface Ω, ∀ y ∈ boundary Ω, Diophantine (Ω.normal y) →
      ‖gbar x - gbar y‖ ≤ (R * B) * dist x y ^ α := by
    filter_upwards [hae, aeBoundary Ω] with x hx hxΩ y hy _
    rw [← hx, ← hevery y hy]
    refine (hh α hα hα' x hxΩ y hy).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact (mul_le_mul_of_nonneg_left (rmsBound hsize Ω hd hg hB) (hCh α hα hα').le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB.1)
  have hgSmooth := diagonalSmooth hg ε
  have hgL2 := (normTwoBound hB.1 hgSmooth.continuous.aestronglyMeasurable
    ((aeBoundary Ω).mono fun x hx => datumValue hB hx (ε⁻¹ • x))).2
  intro F hF hc hsupport
  have hFnear : SmoothNear (closure Ω.interior) F := smoothNearOfGlobal hF
  obtain ⟨φ, hφ⟩ := solveTest hsolve Ω hd
    (A := oscillating (adjoint A) ε) (ell := ell)
    ⟨hE.1, fun x ξ => (hEA hE).2 (ε⁻¹ • x) ξ⟩
    (fun i j α β => ((hAA hA).2 i j α β).comp (contDiff_id.const_smul ε⁻¹))
    .dirichlet F hFnear (by intro h; cases h)
  obtain ⟨φ₀, hφ₀⟩ := solveTest hsolve Ω hd hHA (fun _ _ _ _ => contDiff_const)
    .dirichlet F hFnear (by intro h; cases h)
  have hexp : BdryExpansionProblem Ω .dirichlet (adjoint A) Hstar χstar U ε F φ φ₀ :=
    ⟨hεpos, hε.2, hFnear, hφ, hφ₀, hU⟩
  have htest := envelopeBudget hF hc hsupport hφ₀ (fun y hy => hpart y (hN hy))
    hψ hov hmom
  obtain ⟨hI, _, hdual⟩ := dual ε U (diagonalDatum g ε) u F φ φ₀ hu hexp
  obtain ⟨_, _, havg⟩ := average ε (R * B) g gbar F φ₀ U P ψ ⟨hεpos, hερ⟩ hg
    (datumWeaken hB le_rfl hRbudget) hdata hmod hU htest
  obtain ⟨hI₀, _, hpair₀⟩ := hu₀.2.2 φ₀ hφ₀.1 hφ₀.2.2.1
  have heq : (fun x => inner ℝ (u₀ x) (ellipticOp (adjoint (fun _ => H)) φ₀ x)) =ᵐ[bulk Ω]
      fun x => inner ℝ (u₀ x) (F x) := by
    filter_upwards [ae_restrict_mem (domainOpen Ω).measurableSet] with x hx
    exact congrArg (inner ℝ (u₀ x)) (hφ₀.2.1 hx)
  rw [integral_congr_ae heq] at hpair₀
  obtain ⟨hint, hpair⟩ := pairSub hI (hI₀.congr heq)
  refine ⟨hint, ?_⟩
  rw [hpair, hpair₀, sub_neg_eq_add]
  change |(∫ x, inner ℝ (u x) (F x) ∂bulk Ω) + ∫ x, rateLimitD Ω H gbar φ₀ x ∂surface Ω| ≤ _
  let I := ∫ x, inner ℝ (u x) (F x) ∂bulk Ω
  let J₁ := ∫ x, bdryDirichletIntegrand Ω (oscillating (adjoint A) ε)
    U (diagonalDatum g ε) φ₀ x ∂surface Ω
  let J₀ := ∫ x, rateLimitD Ω H gbar φ₀ x ∂surface Ω
  change |I + J₀| ≤ _
  have hF₂ : 0 ≤ normLp 2 (bulk Ω) F := lpNorm_nonneg
  have hpre : Real.sqrt ε * (bdryLog ε) ^ 2 ≤
      L * ε ^ (lowDimensionalBase d - σ) := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Real.sqrt_nonneg _)).trans (absorb ε hε)
  have hdual' : |I + J₁| ≤ Cd * (L * ε ^ (lowDimensionalBase d - σ)) *
      (S * B) * normLp 2 (bulk Ω) F := calc
    _ ≤ _ := hdual
    _ = Cd * (Real.sqrt ε * (bdryLog ε) ^ 2) *
        normLp 2 (surface Ω) (diagonalDatum g ε) * normLp 2 (bulk Ω) F := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hpre hCd.le) hgL2 lpNorm_nonneg
        (mul_nonneg hCd.le (mul_nonneg hL.le (Real.rpow_nonneg hεpos.le _)))) hF₂
  calc
    |I + J₀| = |(I + J₁) - (J₁ - J₀)| := by congr 1; ring
    _ ≤ |I + J₁| + |J₁ - J₀| := abs_sub _ _
    _ ≤ _ := add_le_add hdual' havg
    _ = _ := by ring

end BoundaryLayers
