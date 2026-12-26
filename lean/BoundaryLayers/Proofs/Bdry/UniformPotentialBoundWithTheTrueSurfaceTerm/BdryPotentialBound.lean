/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Bdry.UniformPotentialBoundWithTheTrueSurfaceTerm.BdryDepthPotential
public import BoundaryLayers.Statements.Bdry.Correctors
public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Bdry.ExplicitGradientKernelAndWeakIdentity.BdryKernelBounds
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.InwardCollarAndStripGeometry.StripVolume
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The true-boundary term in the skew potential estimate of PROOF §5.2.
The flux decomposition and primitive are from SZ16 L718–754.
The Neumann depth weight is from KLS L786–791. -/

open MeasureTheory Set Filter Metric
open scoped ContDiff BigOperators ENNReal Topology

noncomputable section

namespace BoundaryLayers

open BdryPotentialTools

variable {d m : ℕ}

private theorem basisNorm (i : Fin d) : ‖basis i‖ = 1 := by
  simp [basis, EuclideanSpace.single, PiLp.norm_single]

private theorem derivSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (h : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (derivCoord j f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private def kernel (j : Fin d) (x y : Point d) : ℝ :=
  bdryLaplaceGradient (x - y) j

private theorem kernelMeasurable (j : Fin d) (x : Point d) : Measurable (kernel j x) := by
  have h : Measurable (fun y : Point d => x - y) :=
    (continuous_const.sub continuous_id).measurable
  unfold kernel bdryLaplaceGradient
  simp only [PiLp.smul_apply, smul_eq_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  let P : Point d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) j
  exact (measurable_const.mul (h.norm.pow_const d).inv).mul
    (P.continuous.measurable.comp h)

private theorem kernelValue {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : Point d, z ≠ 0 → ‖bdryLaplaceGradient z‖ ≤ C * ‖z‖ ^ (1 - (d : ℝ)))
    (i : Fin d) (x y : Point d) : ‖kernel i x y‖ ≤ C * dist x y ^ (1 - (d : ℝ)) := by
  by_cases hxy : x = y
  · simpa [hxy, kernel, bdryLaplaceGradient] using
      mul_nonneg hC (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (1 - (d : ℝ)))
  · rw [dist_eq_norm]
    exact (PiLp.norm_apply_le (bdryLaplaceGradient (x - y)) i).trans
      (h _ (sub_ne_zero.mpr hxy))

private theorem kernelAt (hs : ContDiffOn ℝ ∞ (bdryLaplaceGradient : Point d → Point d) {0}ᶜ)
    (i : Fin d) (x y : Point d) (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (kernel i x) y := by
  have hmem : x - y ∈ ({0}ᶜ : Set (Point d)) := by simpa using sub_ne_zero.mpr hxy
  have h := hs.contDiffAt (isOpen_compl_singleton.mem_nhds hmem)
  exact (PiLp.proj 2 (fun _ : Fin d => ℝ) i).contDiff.contDiffAt.comp y
    (h.comp y (contDiff_const.sub contDiff_id).contDiffAt)

private theorem kernelDeriv
    (hs : ContDiffOn ℝ ∞ (bdryLaplaceGradient : Point d → Point d) {0}ᶜ) {C : ℝ}
    (h : ∀ z : Point d, z ≠ 0 → ‖fderiv ℝ bdryLaplaceGradient z‖ ≤ C * ‖z‖ ^ (-(d : ℝ)))
    (i j : Fin d) (x y : Point d) (hxy : x ≠ y) :
    ‖derivCoord j (kernel i x) y‖ ≤ C * (dist x y ^ d)⁻¹ := by
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hmem : x - y ∈ ({0}ᶜ : Set (Point d)) := by simpa using hn
  have hk := ((hs.contDiffAt (isOpen_compl_singleton.mem_nhds hmem)).differentiableAt
    (by simp)).hasFDerivAt
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have hcomp := (PiLp.proj 2 (fun _ : Fin d => ℝ) i).hasFDerivAt.comp y (hk.comp y hshift)
  rw [derivCoord, show fderiv ℝ (kernel i x) y = _ from hcomp.fderiv]
  change ‖(fderiv ℝ bdryLaplaceGradient (x - y) (-basis j)) i‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ bdryLaplaceGradient (x - y) (-basis j)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖fderiv ℝ bdryLaplaceGradient (x - y)‖ := by
      simpa [basisNorm] using
        (fderiv ℝ bdryLaplaceGradient (x - y)).le_opNorm (-basis j)
    _ ≤ _ := by
      simpa only [dist_eq_norm, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] using h _ hn

private def unitBump (d : ℕ) : ContDiffBump (0 : Point d) := ⟨1, 2, by norm_num, by norm_num⟩

private def bump (x : Point d) (a : ℝ) (y : Point d) : ℝ :=
  unitBump d (a⁻¹ • (y - x))

private theorem bumpSmooth (x : Point d) (a : ℝ) : ContDiff ℝ ∞ (bump x a) :=
  (unitBump d).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

private theorem bumpDist {a : ℝ} (ha : 0 < a) (x y : Point d) :
    ‖a⁻¹ • (y - x)‖ = dist x y / a := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), dist_comm, dist_eq_norm]
  ring

private theorem bumpOne (x y : Point d) {a : ℝ} (ha : 0 < a) (hy : dist x y ≤ a) :
    bump x a y = 1 :=
  (unitBump d).one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, bumpDist ha]
    exact (div_le_iff₀ ha).mpr (by simpa [unitBump] using hy))

private theorem bumpZero (x y : Point d) {a : ℝ} (ha : 0 < a) (hy : 2 * a ≤ dist x y) :
    bump x a y = 0 :=
  (unitBump d).zero_of_le_dist (by
    rw [dist_zero_right, bumpDist ha]
    exact (le_div_iff₀ ha).mpr hy)

private theorem bumpGradBound (d : ℕ) :
    ∃ M > 0, ∀ (x y : Point d) (a : ℝ), 0 < a → ∀ j,
      ‖derivCoord j (bump x a) y‖ ≤ M * a⁻¹ := by
  let b := unitBump d
  have hb : ContDiff ℝ ∞ (b : Point d → ℝ) := b.contDiff
  have hc : Continuous (fderiv ℝ (b : Point d → ℝ)) := hb.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport (b.hasCompactSupport.fderiv (𝕜 := ℝ)).norm
  let M := max 1 B
  refine ⟨M, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro x y a ha j
  have hbAt := (hb.differentiable (by simp) (a⁻¹ • (y - x))).hasFDerivAt
  have hs := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul a⁻¹
  rw [derivCoord, show fderiv ℝ (bump x a) y = _ from (hbAt.comp y hs).fderiv]
  change ‖fderiv ℝ (b : Point d → ℝ) (a⁻¹ • (y - x)) (a⁻¹ • basis j)‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ (b : Point d → ℝ) (a⁻¹ • (y - x))‖ * a⁻¹ := by
      simpa [norm_smul, basisNorm, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] using
        (fderiv ℝ (b : Point d → ℝ) (a⁻¹ • (y - x))).le_opNorm (a⁻¹ • basis j)
    _ ≤ M * a⁻¹ := mul_le_mul_of_nonneg_right
      ((hB (mem_range_self (a⁻¹ • (y - x)))).trans (le_max_right ..)) (inv_nonneg.mpr ha.le)

private def cutKernel (i : Fin d) (x : Point d) (a : ℝ) (y : Point d) : ℝ :=
  (1 - bump x a y) * kernel i x y

private theorem cutKernelZero (i : Fin d) (x y : Point d) {a : ℝ} (ha : 0 < a)
    (hy : dist x y < a) : cutKernel i x a y = 0 :=
  by simp [cutKernel, bumpOne x y ha hy.le]

private theorem cutKernelLocalZero (i : Fin d) (x y : Point d) {a : ℝ} (ha : 0 < a)
    (hy : dist x y < a) : cutKernel i x a =ᶠ[𝓝 y] 0 := by
  refine mem_of_superset
    (isOpen_ball.mem_nhds (show y ∈ ball x a by simpa [mem_ball, dist_comm] using hy)) ?_
  intro z hz
  exact cutKernelZero i x z ha (by simpa [mem_ball, dist_comm] using hz)

private theorem cutKernelSmooth
    (hs : ContDiffOn ℝ ∞ (bdryLaplaceGradient : Point d → Point d) {0}ᶜ)
    (i : Fin d) (x : Point d) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (cutKernel i x a) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : dist x y < a
  · exact contDiffAt_const.congr_of_eventuallyEq (cutKernelLocalZero i x y ha hy)
  · have hxy := ne_of_gt (ha.trans_le (le_of_not_gt hy))
    exact (contDiffAt_const.sub (bumpSmooth x a).contDiffAt).mul
      (kernelAt hs i x y (dist_ne_zero.mp hxy))

private theorem cutKernelValue (i : Fin d) (x y : Point d) (a : ℝ) :
    ‖cutKernel i x a y‖ ≤ ‖kernel i x y‖ := by
  have h₀ := (unitBump d).nonneg' (a⁻¹ • (y - x))
  have h₁ := (unitBump d).le_one (x := a⁻¹ • (y - x))
  change 0 ≤ bump x a y at h₀
  change bump x a y ≤ 1 at h₁
  rw [cutKernel, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private theorem cutKernelDeriv (hd : 2 ≤ d)
    (hs : ContDiffOn ℝ ∞ (bdryLaplaceGradient : Point d → Point d) {0}ᶜ) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hK : ∀ z : Point d, z ≠ 0 → ‖bdryLaplaceGradient z‖ ≤ C * ‖z‖ ^ (1 - (d : ℝ)))
    (hD : ∀ z : Point d, z ≠ 0 → ‖fderiv ℝ bdryLaplaceGradient z‖ ≤ C * ‖z‖ ^ (-(d : ℝ)))
    (i j : Fin d) (x y : Point d) {a : ℝ} (ha : 0 < a)
    (hB : ‖derivCoord j (bump x a) y‖ ≤ M * a⁻¹) :
    ‖derivCoord j (cutKernel i x a) y‖ ≤
      C * (1 + 2 * M) * ({z | a ≤ dist x z} : Set (Point d)).indicator
        (fun z => (dist x z ^ d)⁻¹) y := by
  by_cases hy : dist x y < a
  · have he := (cutKernelLocalZero i x y ha hy).fderiv_eq (𝕜 := ℝ)
    simp [derivCoord, he, indicator, not_le.mpr hy]
  have hle := le_of_not_gt hy
  have ht : 0 < dist x y := ha.trans_le hle
  have hxy : x ≠ y := dist_ne_zero.mp ht.ne'
  rw [indicator_of_mem (show y ∈ {z | a ≤ dist x z} from hle)]
  have hbd := (bumpSmooth x a).differentiable (by simp) y
  have hkd := (kernelAt hs i x y hxy).differentiableAt (by simp)
  have hprod : derivCoord j (cutKernel i x a) y =
      (1 - bump x a y) * derivCoord j (kernel i x) y +
        (-derivCoord j (bump x a) y) * kernel i x y := by
    unfold cutKernel derivCoord
    rw [fderiv_fun_mul (hbd.const_sub 1) hkd, fderiv_const_sub]
    simp [smul_eq_mul, mul_comm]
  have hfirst : ‖(1 - bump x a y) * derivCoord j (kernel i x) y‖ ≤
      C * (dist x y ^ d)⁻¹ := by
    have h₀ : 0 ≤ bump x a y := (unitBump d).nonneg
    have h₁ : bump x a y ≤ 1 := (unitBump d).le_one
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
      (kernelDeriv hs hD i j x y hxy)
  have hsecond : ‖(-derivCoord j (bump x a) y) * kernel i x y‖ ≤
      2 * M * C * (dist x y ^ d)⁻¹ := by
    by_cases hnear : dist x y ≤ 2 * a
    · have heq : dist x y ^ (1 - (d : ℝ)) = dist x y * (dist x y ^ d)⁻¹ := by
        have hp : dist x y ^ d = dist x y ^ (d - 1) * dist x y := by
          simpa only [show d - 1 + 1 = d by omega] using pow_succ (dist x y) (d - 1)
        rw [rpow_dist (by omega : 1 ≤ d) _ ht.le, hp]
        field_simp [ht.ne']
      have hr : dist x y * a⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ ha]
        exact hnear
      rw [norm_mul, norm_neg]
      calc
        _ ≤ (M * a⁻¹) * (C * dist x y ^ (1 - (d : ℝ))) :=
          mul_le_mul hB (kernelValue hC hK i x y) (norm_nonneg _) (by positivity)
        _ = (dist x y * a⁻¹) * (M * C * (dist x y ^ d)⁻¹) := by rw [heq]; ring
        _ ≤ _ := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hr
            (show 0 ≤ M * C * (dist x y ^ d)⁻¹ by positivity)
    · have he : bump x a =ᶠ[𝓝 y] 0 := by
        have ho : IsOpen {z : Point d | 2 * a < dist x z} :=
          isOpen_lt continuous_const (continuous_const.dist continuous_id)
        refine mem_of_superset (ho.mem_nhds (lt_of_not_ge hnear)) ?_
        exact fun z hz => bumpZero x z ha (le_of_lt hz)
      have hz := he.fderiv_eq (𝕜 := ℝ)
      simpa [derivCoord, hz] using (show 0 ≤ 2 * M * C * (dist x y ^ d)⁻¹ by positivity)
  rw [hprod]
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

private theorem surfaceGrowth (Ω : Domain d) (hd : 2 ≤ d) :
    IsFiniteMeasure (surface Ω) ∧ ∃ C > 0, ∀ (x : Point d) (r : ℝ), 0 < r →
      (surface Ω).real (ball x r) ≤ C * r ^ (d - 1) := by
  obtain ⟨C, hC, hball⟩ := DomainSurfaceBall.proof Ω hd
  have h (x : Point d) (r : ℝ) (hr : 0 < r) :
      surface Ω (ball x r) ≤ ENNReal.ofReal (C * r ^ (d - 1)) :=
    hball Ω.interior Ω.normal (referenceClass Ω) x r hr
  refine ⟨?_, C, hC, fun x r hr => (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x r hr)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))⟩
  obtain ⟨R, hR, hsub⟩ := (Ω.bounded.closure.subset
    (show boundary Ω ⊆ closure Ω.interior from frontier_subset_closure)).exists_pos_norm_lt
  have he : surface Ω univ = surface Ω (ball 0 R) := by
    rw [surface, Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply measurableSet_ball,
      univ_inter, inter_eq_right.mpr]
    exact fun y hy => mem_ball_zero_iff.mpr (hsub y hy)
  exact ⟨he ▸ (lt_of_le_of_lt (h 0 R hR) ENNReal.ofReal_lt_top)⟩

private theorem bulkGrowth (Ω : Domain d) (x : Point d) (r : ℝ) (hr : 0 < r) :
    (bulk Ω).real (ball x r) ≤ (volume : Measure (Point d)).real (ball 0 1) * r ^ d := by
  rw [← ballVolume x hr, bulk, measureReal_restrict_apply measurableSet_ball]
  exact measureReal_mono inter_subset_left

private def farPower (p : ℕ) (x : Point d) (a : ℝ) : Point d → ℝ :=
  ({y | a ≤ dist x y} : Set (Point d)).indicator (fun y => (dist x y ^ p)⁻¹)

private theorem farPowerBound (μ : Measure (Point d)) [IsFiniteMeasure μ] (p : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ (x : Point d) (r : ℝ), 0 < r → μ.real (ball x r) ≤ C * r ^ p)
    (x : Point d) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    Integrable (farPower p x a) μ ∧ (∫ y, farPower p x a y ∂μ) ≤
      ((2 + (Real.log 2)⁻¹) * C * 2 ^ p + μ.real univ) * bdryLog a := by
  obtain ⟨N, hN, hNK, hL⟩ := dyadicEndpoint ha ha₁
  have hset : MeasurableSet {y | a ≤ dist x y} :=
    measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable
  have hg (r : ℝ) (hr : 0 < r) :
      (∫ _ in {y | dist x y < r}, (1 : ℝ) ∂μ) ≤ C * r ^ p := by
    simpa [ball, dist_comm, setIntegral_const] using hball x r hr
  obtain ⟨hi, hbound⟩ := criticalTail (dist x) (fun _ => (1 : ℝ))
    (continuous_const.dist continuous_id).measurable (integrable_const _)
    (fun _ => zero_le_one) p N ha hN hg
  unfold farPower
  rw [integrable_indicator_iff hset, integral_indicator hset]
  simp only [mul_one] at hi hbound
  refine ⟨hi, hbound.trans ?_⟩
  have hn : (N : ℝ) ≤ (2 + (Real.log 2)⁻¹) * bdryLog a := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hn
    (mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p))
  have h₂ := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)
  simp only [integral_const, smul_eq_mul, mul_one] at *
  linarith only [h₁, h₂]

private theorem integralComparison {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {g : X → E} {w : X → ℝ}
    (hg : AEStronglyMeasurable g μ) (hw : Integrable w μ) {B : ℝ}
    (h : ∀ᵐ y ∂μ, ‖g y‖ ≤ B * w y) :
    Integrable g μ ∧ ‖∫ y, g y ∂μ‖ ≤ B * ∫ y, w y ∂μ := by
  have hi := (hw.const_mul B).mono' hg h
  refine ⟨hi, (norm_integral_le_integral_norm g).trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi.norm (hw.const_mul B) h

private theorem nearRadial (Ω : Domain d) (hd : 2 ≤ d) (x : Point d) {r : ℝ}
    (hr : 0 < r) :
    let W := (ball x r).indicator (fun y => dist x y ^ (1 - (d : ℝ)))
    Integrable W (bulk Ω) ∧
      (∫ y, W y ∂bulk Ω) ≤ (d : ℝ) * (volume : Measure (Point d)).real (ball 0 1) * r := by
  obtain ⟨hi, he⟩ := radialBall hd x r
  dsimp
  rw [integrable_indicator_iff measurableSet_ball, integral_indicator measurableSet_ball]
  have hμ : (bulk Ω).restrict (ball x r) ≤ volume.restrict (ball x r) :=
    Measure.restrict_mono Subset.rfl Measure.restrict_le_self
  refine ⟨hi.mono_measure Measure.restrict_le_self, ?_⟩
  refine (integral_mono_measure hμ (.of_forall fun _ => Real.rpow_nonneg dist_nonneg _) hi).trans_eq ?_
  rw [he, max_eq_left hr.le]

private def singleRow (j : Fin d) (F : Field d m) : FluxField d m :=
  fun x => vec fun i => if i.1 = j then F x i.2 else 0

private theorem singleRow_row (j k : Fin d) (F : Field d m) :
    fluxRow (singleRow j F) k = if k = j then F else 0 := by
  funext x
  apply PiLp.ext
  intro α
  by_cases h : k = j <;> simp [singleRow, fluxRow, h, vec]

/-- Integration by parts in one column of the primitive, with the boundary
integral on the true surface. -/
private theorem coordinateIBP (hdiv : DomainDivergence.Stmt) (Ω : Domain d) (hd : 2 ≤ d)
    (j : Fin d) {F : Field d m} (hF : ContDiff ℝ ∞ F) :
    Integrable (fun y => Ω.normal y j • F y) (surface Ω) ∧
      (∫ y, derivCoord j F y ∂bulk Ω) = ∫ y, Ω.normal y j • F y ∂surface Ω := by
  classical
  have hs : ContDiff ℝ ∞ (singleRow j F) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin m => ℝ)).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro q
    change ContDiff ℝ ∞ (fun x : Point d => if q.1 = j then F x q.2 else 0)
    by_cases hq : q.1 = j
    · let π : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) q.2
      rw [show (fun x : Point d => if q.1 = j then F x q.2 else 0) =
          π ∘ F by funext x; simp [π, hq]]
      exact π.contDiff.comp hF
    · simpa only [ite_eq_right hq] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Point d => (0 : ℝ)))
  have hnear : SmoothNear (closure Ω.interior) (singleRow j F) :=
    ⟨univ, isOpen_univ, subset_univ _, hs.contDiffOn⟩
  obtain ⟨_, hi, he⟩ := hdiv Ω Ω.interior Ω.normal hd (referenceClass Ω)
    (singleRow j F) hnear (Or.inl Ω.bounded)
  have hDiv : fluxDiv (singleRow j F) = derivCoord j F := by
    funext y
    rw [fluxDiv]
    simp only [singleRow_row]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk, derivCoord]
    · simp
  have hNormal : normalFlux Ω.normal (singleRow j F) = fun y => Ω.normal y j • F y := by
    funext y
    rw [normalFlux]
    simp only [singleRow_row]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [show domainSurface Ω.interior = surface Ω from rfl] at hi he
  rw [show volume.restrict Ω.interior = bulk Ω from rfl] at he
  exact ⟨by simpa only [hNormal] using hi, by simpa only [hDiv, hNormal] using he⟩

private theorem derivProduct {q : Point d → ℝ} {P : Field d m}
    (hq : ContDiff ℝ ∞ q) (hP : ContDiff ℝ ∞ P) (j : Fin d) (y : Point d) :
    derivCoord j (fun z => q z • P z) y =
      q y • derivCoord j P y + derivCoord j q y • P y := by
  rw [derivCoord, fderiv_fun_smul (hq.differentiable (by simp) y) (hP.differentiable (by simp) y)]
  rfl

/-- One derivative of the rescaled primitive, paired with a kernel component.
The boundary term is estimated on the surface rings. -/
private theorem oscillatoryIntegral (Ω : Domain d) (hd : 2 ≤ d)
    (hdiv : DomainDivergence.Stmt) (hkernel : BdryKernelBounds.Stmt) :
    ∃ C > 0, ∀ (a : ℝ) (x : Point d) (i j : Fin d), 0 < a → a ≤ 1 →
      ∀ (P : Field d m) (B : ℝ), 0 ≤ B → ContDiff ℝ ∞ P →
      (∀ y, ‖P y‖ ≤ B) → (∀ y, ‖a • derivCoord j P y‖ ≤ B) →
      let g := fun y => kernel i x y • (a • derivCoord j P y)
      Integrable g (bulk Ω) ∧ ‖∫ y, g y ∂bulk Ω‖ ≤ C * B * a * bdryLog a := by
  have := bulkFinite Ω
  obtain ⟨hfin, S, hS, hsball⟩ := surfaceGrowth Ω hd
  obtain ⟨K, hK, _, hs, hk⟩ := hkernel d hd
  obtain ⟨M, hM, hm⟩ := bumpGradBound d
  let V := (volume : Measure (Point d)).real (ball 0 1)
  let Lc := 2 + (Real.log 2)⁻¹
  let T := Lc * V * 2 ^ d + (bulk Ω).real univ
  let Z := Lc * S * 2 ^ (d - 1) + (surface Ω).real univ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hLc : 0 ≤ Lc := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [Lc]
    positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨1 + K * ((d : ℝ) * V * 2 + Z + (1 + 2 * M) * T), by positivity, ?_⟩
  intro a x i j ha ha₁ P B hB hP hP₀ hP₁
  let q := cutKernel i x a
  let R := fun y => a • derivCoord j P y
  let L := bdryLog a
  have hL : 1 ≤ L := by obtain ⟨_, _, _, h⟩ := dyadicEndpoint ha ha₁; exact h
  have hq : ContDiff ℝ ∞ q := cutKernelSmooth hs i x ha
  have hR : ContDiff ℝ ∞ R := (derivSmooth hP j).const_smul _
  have hker (y) := kernelValue hK.le (fun z hz => (hk z hz).1) i x y
  let near := fun y => (bump x a y * kernel i x y) • R y
  let bulkTerm := fun y => derivCoord j q y • P y
  let bdryTerm := fun y => Ω.normal y j • (q y • P y)
  obtain ⟨hiNear, hnNear⟩ := nearRadial Ω hd x (show 0 < 2 * a by positivity)
  obtain ⟨hiBulk, hnBulk⟩ := farPowerBound (bulk Ω) d hV (bulkGrowth Ω) x ha ha₁
  obtain ⟨hiSurf, hnSurf⟩ := farPowerBound (surface Ω) (d - 1) hS.le hsball x ha ha₁
  have hnear : Integrable near (bulk Ω) ∧
      ‖∫ y, near y ∂bulk Ω‖ ≤ (K * B) * ((d : ℝ) * V * (2 * a)) := by
    have hmeas : Measurable near :=
      ((bumpSmooth x a).continuous.measurable.mul (kernelMeasurable i x)).smul
        hR.continuous.measurable
    refine (integralComparison hmeas.aestronglyMeasurable hiNear
      (B := K * B) ?_).imp_right ?_
    · refine .of_forall fun y => ?_
      by_cases hy : y ∈ ball x (2 * a)
      · rw [indicator_of_mem hy]
        have hb₀ : 0 ≤ bump x a y := (unitBump d).nonneg
        have hb₁ : bump x a y ≤ 1 := (unitBump d).le_one
        dsimp only [near]
        rw [norm_smul, norm_mul, Real.norm_of_nonneg hb₀]
        calc
          _ ≤ ‖kernel i x y‖ * ‖R y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hb₁) (norm_nonneg _)
          _ ≤ (K * dist x y ^ (1 - (d : ℝ))) * B :=
            mul_le_mul (hker y) (hP₁ y) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · dsimp only [near]
        rw [indicator_of_notMem hy, bumpZero x y ha (by
          simpa [mem_ball, not_lt, dist_comm] using hy)]
        simp
    · exact fun h => h.trans (mul_le_mul_of_nonneg_left hnNear (by positivity))
  have hbulk : Integrable bulkTerm (bulk Ω) ∧
      ‖∫ y, bulkTerm y ∂bulk Ω‖ ≤ (K * (1 + 2 * M) * B) * (T * L) := by
    have hmeas := ((derivSmooth hq j).continuous.smul hP.continuous).measurable
    refine (integralComparison hmeas.aestronglyMeasurable hiBulk
      (B := K * (1 + 2 * M) * B) ?_).imp_right ?_
    · refine .of_forall fun y => ?_
      change ‖derivCoord j q y • P y‖ ≤ _
      rw [norm_smul]
      have hq' := cutKernelDeriv hd hs hK.le hM.le
        (fun z hz => (hk z hz).1) (fun z hz => (hk z hz).2) i j x y ha (hm x y a ha j)
      change ‖derivCoord j q y‖ ≤ K * (1 + 2 * M) * farPower d x a y at hq'
      exact (mul_le_mul hq' (hP₀ y) (norm_nonneg _) (hq'.trans' (norm_nonneg _))).trans_eq
        (by ring)
    · exact fun h => h.trans (mul_le_mul_of_nonneg_left hnBulk (by positivity))
  obtain ⟨hiBdry, hibp⟩ := coordinateIBP hdiv Ω hd j (hq.smul hP)
  have hbdry : ‖∫ y, bdryTerm y ∂surface Ω‖ ≤ (K * B) * (Z * L) := by
    refine (integralComparison hiBdry.aestronglyMeasurable hiSurf (B := K * B) ?_).2.trans
      (mul_le_mul_of_nonneg_left hnSurf (by positivity))
    filter_upwards [ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (s := boundary Ω) isClosed_frontier.measurableSet] with y hy
    have hnormal := ((Ω.definingFunction).choose_spec.2.2 y hy).2.1
    have hny : ‖Ω.normal y j‖ ≤ 1 := (PiLp.norm_apply_le (Ω.normal y) j).trans_eq hnormal
    by_cases hyx : a ≤ dist x y
    · rw [farPower, indicator_of_mem (show y ∈ {z | a ≤ dist x z} from hyx)]
      calc
        ‖bdryTerm y‖ ≤ ‖q y‖ * ‖P y‖ := by
          simp only [bdryTerm, norm_smul]
          exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hny
        _ ≤ (K * dist x y ^ (1 - (d : ℝ))) * B :=
          mul_le_mul ((cutKernelValue i x y a).trans (hker y)) (hP₀ y) (norm_nonneg _) (by positivity)
        _ = _ := by rw [rpow_dist (by omega : 1 ≤ d) _ dist_nonneg]; ring
    · change ‖Ω.normal y j • (q y • P y)‖ ≤ _
      rw [farPower, indicator_of_notMem (show y ∉ {z | a ≤ dist x z} from hyx),
        show q y = 0 from cutKernelZero i x y ha (lt_of_not_ge hyx)]
      simp
  have hiQ : Integrable (fun y => q y • derivCoord j P y) (bulk Ω) :=
    (((hq.smul (derivSmooth hP j)).continuous.continuousOn.integrableOn_compact
      Ω.bounded.isCompact_closure).mono_set subset_closure)
  have hparts : (∫ y, q y • derivCoord j P y ∂bulk Ω) =
      (∫ y, bdryTerm y ∂surface Ω) - (∫ y, bulkTerm y ∂bulk Ω) := by
    have hi' : (∫ y, derivCoord j (fun z => q z • P z) y ∂bulk Ω) =
        ∫ y, bdryTerm y ∂surface Ω := hibp
    simp_rw [derivProduct hq hP j] at hi'
    rw [integral_add hiQ hbulk.1] at hi'
    exact eq_sub_of_add_eq hi'
  have hsplit : (fun y => kernel i x y • (a • derivCoord j P y)) =
      fun y => near y + a • (q y • derivCoord j P y) := by
    funext y
    simp only [near, q, R, cutKernel, smul_smul]
    rw [← add_smul]
    congr 1
    ring
  rw [hsplit]
  refine ⟨hnear.1.add (hiQ.smul a), ?_⟩
  have he := integral_add hnear.1 (hiQ.smul a)
  change (∫ y, near y + a • (q y • derivCoord j P y) ∂bulk Ω) = _ at he
  rw [he]
  simp only [Pi.smul_apply, integral_smul, hparts]
  calc
    _ ≤ ‖∫ y, near y ∂bulk Ω‖ +
        a * (‖∫ y, bdryTerm y ∂surface Ω‖ + ‖∫ y, bulkTerm y ∂bulk Ω‖) := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le
    _ ≤ (K * B) * ((d : ℝ) * V * (2 * a)) +
        a * ((K * B) * (Z * L) + (K * (1 + 2 * M) * B) * (T * L)) := add_le_add hnear.2 (mul_le_mul_of_nonneg_left
          (add_le_add hbdry hbulk.2) ha.le)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hL
        (show 0 ≤ (K * B) * ((d : ℝ) * V * (2 * a)) by positivity)
      have h' : 0 ≤ B * a * L := by positivity
      linarith only [h, h']

private theorem finiteBounds {I : Type*} [Finite I] {P : I → ℝ → Prop}
    (hex : ∀ i, ∃ B, P i B) (hmono : ∀ i {B D}, B ≤ D → P i B → P i D) :
    ∃ B > 0, ∀ i, P i B := by
  choose B hB using hex
  obtain ⟨D, hD⟩ := Finite.bddAbove_range B
  exact ⟨max 1 D, zero_lt_one.trans_le (le_max_left ..),
    fun i => hmono i ((hD (mem_range_self i)).trans (le_max_right ..)) (hB i)⟩

private theorem coefficientBound (A : Coeff d m) (hA : SmoothCoefficients A) :
    ∃ B > 0, ∀ i j α β (y : Point d), ‖A y i j α β‖ ≤ B := by
  let I := Fin d × Fin d × Fin m × Fin m
  let f := fun (i : I) y => A y i.1 i.2.1 i.2.2.1 i.2.2.2
  obtain ⟨B, hB, hb⟩ := finiteBounds (P := fun (i : I) B => ∀ y, ‖f i y‖ ≤ B)
    (fun i => by
      have h : TorusSmooth (f i) := ⟨hA.2 _ _ _ _,
        fun y z => by dsimp [f]; rw [hA.1 y z]⟩
      obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d (f i) h).2 0
      exact ⟨B, fun y => hB [] (by simp) y⟩)
    (by intro i B D hBD h y; exact (h y).trans hBD)
  exact ⟨B, hB, fun i j α β y => hb (i, j, α, β) y⟩

private theorem primitiveBound (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) (hΦ : HasFluxPotential A H χ Φ) :
    ∃ B > 0, ∀ j i k β, CellJetBound 1 B (Φ j i k β) := by
  let I := Fin d × Fin d × Fin d × Fin m
  let f := fun (i : I) => Φ i.1 i.2.1 i.2.2.1 i.2.2.2
  obtain ⟨B, hB, hb⟩ := finiteBounds (P := fun (i : I) B => CellJetBound 1 B (f i))
    (fun i => by
      have h := hΦ.1 i.1 i.2.1 i.2.2.1 i.2.2.2
      obtain ⟨B, _, hB⟩ := (TorusSmoothData.proof d (f i) ⟨h.1, h.2.1⟩).2 1
      exact ⟨B, hB⟩)
    (by intro i B D hBD h w hw y; exact (h w hw y).trans hBD)
  exact ⟨B, hB, fun j i k β => hb (j, i, k, β)⟩

private theorem coefficientRowBound {A : Coeff d m} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j α β y, ‖A y i j α β‖ ≤ B) (W : FluxField d m) (i : Fin d)
    (y : Point d) : ‖fluxRow (actOnGradient A W) i y‖ ≤
      (Real.sqrt m * ((d : ℝ) * (m : ℝ) * B)) * ‖W y‖ := by
  let D := (d : ℝ) * (m : ℝ) * B * ‖W y‖
  let v := fluxRow (actOnGradient A W) i y
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hv (α : Fin m) : ‖v α‖ ≤ D := by
    change ‖∑ j, ∑ β, A y i j α β * W y (j, β)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin d, ∑ _β : Fin m, B * ‖W y‖ := by
        apply Finset.sum_le_sum
        intro j _
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hA i j α β y) (PiLp.norm_apply_le (W y) (j, β)) (norm_nonneg _) hB
      _ = D := by simp [D, nsmul_eq_mul, mul_assoc]
  have hv' : ‖v‖ ^ 2 ≤ (m : ℝ) * D ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _α : Fin m, D ^ 2 :=
        Finset.sum_le_sum fun α _ => pow_le_pow_left₀ (norm_nonneg _) (hv α) _
      _ = _ := by simp [nsmul_eq_mul]
  have hs := Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
  have hh : ‖v‖ ≤ Real.sqrt m * D := by
    apply le_of_sq_le_sq _ (by positivity)
    simpa only [mul_pow, hs] using hv'
  simpa only [D, mul_assoc] using hh

private theorem affineCellDeriv (χ : Corrector d m) (k : Fin d) (β : Fin m) {a : ℝ}
    (ha : 0 < a) (hχ : ContDiff ℝ ∞ (χ k β)) :
    ContDiff ℝ ∞ (affineCell χ a k β) ∧
      ∀ j y, derivCoord j (affineCell χ a k β) y =
        derivCoord j (fun z => affine k β z + χ k β z) (a⁻¹ • y) := by
  let f := fun z => affine k β z + χ k β z
  have hf : ContDiff ℝ ∞ f := by
    exact ((PiLp.proj 2 (fun _ : Fin d => ℝ) k).contDiff.smul contDiff_const).add hχ
  let g := fun y : Point d => f (a⁻¹ • y)
  have hres := CellRescale.proof d f hf a 0 ha
  have hg : ContDiff ℝ ∞ g := by simpa only [g, zero_add] using hres.1
  have he : affineCell χ a k β = fun y => a • g y := by
    funext y
    simp only [affineCell, g, f, affine, smul_add, PiLp.smul_apply, smul_eq_mul, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  refine ⟨he ▸ hg.const_smul a, fun j y => ?_⟩
  have hj : derivCoord j g y = a⁻¹ • derivCoord j f (a⁻¹ • y) := by
    simpa only [g, cellDerivs, zero_add, List.length_cons, List.length_nil, zero_add, pow_one] using
      hres.2.1 [j] y
  rw [he, derivCoord, fderiv_fun_const_smul (hg.differentiable (by simp) y)]
  change a • derivCoord j g y = _
  rw [hj, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

private def remainderRow (A : Coeff d m) (χ U : Corrector d m) (a : ℝ)
    (i k : Fin d) (β : Fin m) : Field d m :=
  fluxRow (actOnGradient (oscillating A a) (gradVec (bdryRemainder χ U a k β))) i

private theorem fluxDecomposition (A : Coeff d m) (H : Tensor d m)
    (χ U : Corrector d m) {a : ℝ} (ha : 0 < a) (i k : Fin d) (β : Fin m)
    (y : Point d) (hχ : ContDiff ℝ ∞ (χ k β)) (hU : DifferentiableAt ℝ (U k β) y) :
    fluxRow (bdryFluxDefect A H U a k β) i y =
      fluxDefect A H χ i k β (a⁻¹ • y) + remainderRow A χ U a i k β y := by
  obtain ⟨hc, he⟩ := affineCellDeriv χ k β ha hχ
  have hdiff := hc.differentiable (by simp) y
  have hderiv (j : Fin d) : derivCoord j (U k β) y =
      derivCoord j (fun z => affine k β z + χ k β z) (a⁻¹ • y) +
        derivCoord j (bdryRemainder χ U a k β) y := by
    rw [← he j y]
    unfold bdryRemainder derivCoord
    rw [fderiv_fun_sub hU hdiff, sub_apply, add_sub_cancel]
  apply PiLp.ext
  intro α
  change (∑ j, ∑ γ, A (a⁻¹ • y) i j α γ * derivCoord j (U k β) y γ) - H i k α β =
    ((∑ j, ∑ γ, A (a⁻¹ • y) i j α γ *
        derivCoord j (fun z => affine k β z + χ k β z) (a⁻¹ • y) γ) - H i k α β) +
      (∑ j, ∑ γ, A (a⁻¹ • y) i j α γ * derivCoord j (bdryRemainder χ U a k β) y γ)
  simp_rw [hderiv, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem remainderContinuousOn (Ω : Domain d) {A : Coeff d m}
    (hA : SmoothCoefficients A) (χ U : Corrector d m) {a : ℝ} (ha : 0 < a)
    (i k : Fin d) (β : Fin m) (hχ : ContDiff ℝ ∞ (χ k β))
    (hU : SmoothNear (closure Ω.interior) (U k β)) :
    ContinuousOn (remainderRow A χ U a i k β) Ω.interior := by
  obtain ⟨O, hO, hsub, hUO⟩ := hU
  have hc := (affineCellDeriv χ k β ha hχ).1
  have hY : ContDiffOn ℝ ∞ (bdryRemainder χ U a k β) O := hUO.sub hc.contDiffOn
  have hcoord (j : Fin d) (γ : Fin m) :
      ContinuousOn (fun y => derivCoord j (bdryRemainder χ U a k β) y γ) O := by
    have hf := hY.continuousOn_fderiv_of_isOpen hO (by simp)
    have h := hf.clm_apply (continuousOn_const (c := basis j))
    let π : Value m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) γ
    exact π.continuous.comp_continuousOn h
  apply ContinuousOn.mono ?_ (subset_closure.trans hsub)
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.continuous.comp_continuousOn
  apply continuousOn_pi.2
  intro α
  change ContinuousOn (fun y : Point d => ∑ j, ∑ γ,
    A (a⁻¹ • y) i j α γ * derivCoord j (bdryRemainder χ U a k β) y γ) O
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_finsetSum
  intro γ _
  exact ((hA.2 i j α γ).continuous.comp (continuous_id.const_smul a⁻¹)).continuousOn.mul
    (hcoord j γ)

private theorem oscillatingRowIntegral (Ω : Domain d) (A : Coeff d m) (H : Tensor d m)
    (χ : Corrector d m) (Φ : FluxPotential d m) (hΦ : HasFluxPotential A H χ Φ)
    {C B a : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (hjet : ∀ j i k β, CellJetBound 1 B (Φ j i k β))
    (i l k : Fin d) (β : Fin m) (x : Point d)
    (hosc : ∀ (j : Fin d) (P : Field d m), 0 ≤ B → ContDiff ℝ ∞ P →
      (∀ y, ‖P y‖ ≤ B) → (∀ y, ‖a • derivCoord j P y‖ ≤ B) →
      Integrable (fun y => kernel l x y • (a • derivCoord j P y)) (bulk Ω) ∧
      ‖∫ y, kernel l x y • (a • derivCoord j P y) ∂bulk Ω‖ ≤ C * B * a * bdryLog a) :
    let f := fun y => kernel l x y • fluxDefect A H χ i k β (a⁻¹ • y)
    Integrable f (bulk Ω) ∧ ‖∫ y, f y ∂bulk Ω‖ ≤ (d : ℝ) * C * B * a * bdryLog a := by
  let P := fun (j : Fin d) (y : Point d) => Φ j i k β (a⁻¹ • y)
  have hscale (j : Fin d) := CellRescale.proof d (Φ j i k β) (hΦ.1 j i k β).1 a 0 ha
  have hP (j : Fin d) : ContDiff ℝ ∞ (P j) := by simpa [P] using (hscale j).1
  have hPd (j : Fin d) (y : Point d) :
      a • derivCoord j (P j) y = derivCoord j (Φ j i k β) (a⁻¹ • y) := by
    have h := (hscale j).2.1 [j] y
    simp only [zero_add, cellDerivs, List.length_cons, List.length_nil, pow_one] at h
    change derivCoord j (P j) y = _ at h
    rw [h, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hbound (j : Fin d) := hosc j (P j) hB (hP j)
    (fun y => hjet j i k β [] (by simp) (a⁻¹ • y))
    (fun y => by
      rw [hPd]
      exact hjet j i k β [j] (by simp) (a⁻¹ • y))
  let f := fun j y => kernel l x y • (a • derivCoord j (P j) y)
  have hsum : (fun y => kernel l x y • fluxDefect A H χ i k β (a⁻¹ • y)) =
      fun y => ∑ j, f j y := by
    funext y
    rw [hΦ.2 i k β, Finset.smul_sum]
    simp only [f, hPd]
  rw [hsum]
  refine ⟨integrable_finsetSum _ (fun j _ => (hbound j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hbound j).1)]
  calc
    _ ≤ ∑ j : Fin d, ‖∫ y, f j y ∂bulk Ω‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, C * B * a * bdryLog a :=
      Finset.sum_le_sum fun j _ => (hbound j).2
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The oscillating defect contributes the true surface integral and the bulk
ring estimate. The corrector remainder contributes the depth potential.
PROOF §5.2, SZ16 L718–754, KLS L786–791. -/
public theorem BdryPotentialBound.of_inputs (hremainder : BdryNeumannRemainder.Stmt) :
    BdryPotentialBound.Stmt := by
  intro d m Ω A ell χ H Φ hd hell hA hχ hΦ
  obtain ⟨K, hK, _, _, hk⟩ := BdryKernelBounds.proof d hd
  obtain ⟨C, hC, hosc⟩ :=
    oscillatoryIntegral (m := m) Ω hd DomainDivergence.proof BdryKernelBounds.proof
  obtain ⟨D, hD, hdepth'⟩ :=
    BdryDepthPotential.of_inputs FixedCollarVolume.proof LocalCollarVolume.proof Ω hd
  obtain ⟨R, hR, hrem⟩ := hremainder Ω A ell χ H Φ hd hell hA hχ hΦ
  obtain ⟨B, hB, hcoeff⟩ := coefficientBound A hA
  obtain ⟨P, hP, hjet⟩ := primitiveBound A H χ Φ hΦ
  let E := K * (Real.sqrt m * ((d : ℝ) * (m : ℝ) * B) * R) * D
  let F := (d : ℝ) * C * P
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1 + 2 * (E + F), by positivity, ?_⟩
  intro a U ha ha₁ hU k β l i x
  let L := bdryLog a
  have hL : 1 ≤ L := by
    obtain ⟨_, _, _, h⟩ := dyadicEndpoint ha ha₁
    exact h
  have hL₂ : L ≤ L ^ 2 := by nlinarith
  have hclass := DomainClassBasic.proof Ω Ω.interior Ω.normal hd (referenceClass Ω)
  have hopen := hclass.1
  let b := bdryFluxDefect A H U a k β
  let q := fun i => remainderRow A χ U a i k β
  have hb (i : Fin d) : ∀ᵐ y ∂bulk Ω,
      fluxRow b i y = fluxDefect A H χ i k β (a⁻¹ • y) + q i y := by
    filter_upwards [ae_restrict_mem (μ := volume) hopen.measurableSet] with y hy
    obtain ⟨O, hO, hsub, hsm⟩ := (hU k β).1
    have hdiff := (hsm.contDiffAt (hO.mem_nhds (hsub (subset_closure hy)))).differentiableAt
      (by simp)
    exact fluxDecomposition A H χ U ha i k β y (hχ k β).1 hdiff
  have hpair (j i : Fin d) : Integrable (fun y => kernel j x y • fluxRow b i y) (bulk Ω) ∧
      ‖∫ y, kernel j x y • fluxRow b i y ∂bulk Ω‖ ≤ (E + F) * a * L ^ 2 := by
    obtain ⟨hi, hbound⟩ := hdepth' x a ha ha₁
    have hmeas : AEStronglyMeasurable (fun y => kernel j x y • q i y) (bulk Ω) :=
      (kernelMeasurable j x).aestronglyMeasurable.smul
        ((remainderContinuousOn Ω hA χ U ha i k β (hχ k β).1 (hU k β).1).aestronglyMeasurable
          hopen.measurableSet)
    let coef := Real.sqrt m * ((d : ℝ) * (m : ℝ) * B)
    have hcoef : 0 ≤ coef := by dsimp [coef]; positivity
    obtain ⟨hrInt, hrBound⟩ := integralComparison hmeas hi (B := K * (coef * R)) (by
      filter_upwards [ae_restrict_mem (μ := volume) hopen.measurableSet] with y hy
      have hgrad := (hrem a U ha ha₁ hU k β y (subset_closure hy)).2
      have hgy : ‖gradVec (bdryRemainder χ U a k β) y‖ ≤ R * min 1 (a / bdryDepth Ω y) := by
        rw [mul_min_of_nonneg _ _ hR.le, mul_one]
        exact le_min hgrad.1 (hgrad.2 hy)
      have hrow : ‖q i y‖ ≤ coef * (R * min 1 (a / bdryDepth Ω y)) :=
        (coefficientRowBound hB.le (fun i j α β z => hcoeff i j α β (a⁻¹ • z))
          (gradVec (bdryRemainder χ U a k β)) i y).trans (mul_le_mul_of_nonneg_left hgy hcoef)
      rw [norm_smul]
      refine (mul_le_mul (kernelValue hK.le (fun z hz => (hk z hz).1) j x y)
        hrow (norm_nonneg _) (by positivity)).trans_eq ?_
      ring)
    have hR' : ‖∫ y, kernel j x y • q i y ∂bulk Ω‖ ≤ E * a * L ^ 2 :=
      hrBound.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by
        dsimp only [E, L, coef]; ring))
    obtain ⟨hoInt, hoBound⟩ := oscillatingRowIntegral Ω A H χ Φ hΦ hP.le ha hjet
      i j k β x (fun s Q => hosc a x j s ha ha₁ Q P)
    have heq : (fun y => kernel j x y • fluxRow b i y) =ᵐ[bulk Ω]
        fun y => kernel j x y • fluxDefect A H χ i k β (a⁻¹ • y) + kernel j x y • q i y := by
      filter_upwards [hb i] with y hy
      rw [hy, smul_add]
    refine ⟨(hoInt.add hrInt).congr heq.symm, ?_⟩
    rw [integral_congr_ae heq, integral_add hoInt hrInt]
    refine (norm_add_le _ _).trans ((add_le_add hoBound hR').trans ?_)
    have h := mul_le_mul_of_nonneg_left hL₂ (mul_nonneg hF ha.le)
    change F * a * L + E * a * L ^ 2 ≤ _
    linarith only [h]
  unfold bdrySkewPotential
  change ‖∫ y, kernel l x y • fluxRow b i y - kernel i x y • fluxRow b l y ∂bulk Ω‖ ≤ _
  rw [integral_sub (hpair l i).1 (hpair i l).1]
  refine (norm_sub_le _ _).trans ((add_le_add (hpair l i).2 (hpair i l).2).trans ?_)
  have h : 0 ≤ a * L ^ 2 := by positivity
  linarith only [h]

end BoundaryLayers
