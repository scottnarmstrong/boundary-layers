/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.BoundaryAverage
public import BoundaryLayers.Statements.Rate.PatchTests
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchFreeze
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchReturn
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchMean
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchAverage
import BoundaryLayers.Proofs.Rate.PatchAveraging.RatePatchSum
import BoundaryLayers.Proofs.Dio.TangentGraphQuadrature.GraphReplacement
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Dio.CertificateAndArithmeticTail.NormalArithmetic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Centered zero-order averaging. SZ16 L667–694 and L3296–3354.
The scaled test and plane estimate use the patch construction of AKMP L1489–1516
and L1566–1626. -/

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology ENNReal

noncomputable section

namespace BoundaryLayers
namespace RateNeumannAverage

variable {d m : ℕ}

public theorem orders (d : ℕ) {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hloss : (3 / 2 : ℝ) * δ ≤ σ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ lowDimensionalBase d - σ ≤ (1 - δ) * α / 2 ∧
      ∃ N : ℕ, lowDimensionalBase d - σ ≤ (N : ℝ) * δ := by
  have hd : lowDimensionalBase d ≤ 1 / 2 := by
    unfold lowDimensionalBase
    split <;> norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt ((lowDimensionalBase d - σ) / δ)
  refine ⟨1 - δ, by linarith, by linarith, ?_, N, ((div_lt_iff₀ hδ).mp hN).le⟩
  nlinarith [sq_nonneg δ]

public theorem smallScale {δ A r : ℝ} (hδ : δ < 1) (hr : 0 < r) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ρ, A * Real.sqrt (ε ^ (1 - δ)) ≤ r := by
  have hc : Continuous (fun ε : ℝ => A * Real.sqrt (ε ^ (1 - δ))) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      (Real.continuous_rpow_const (sub_nonneg.mpr hδ.le)))
  have h₀ : A * Real.sqrt ((0 : ℝ) ^ (1 - δ)) = 0 := by simp [Real.zero_rpow (sub_pos.mpr hδ).ne']
  have he : ∀ᶠ ε : ℝ in 𝓝 0, A * Real.sqrt (ε ^ (1 - δ)) < r :=
    hc.continuousAt.eventually_lt continuousAt_const (by rwa [h₀])
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min 1 (s / 2), ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩, ?_⟩
  intro ε hε
  exact (hsub (show ε ∈ Metric.ball 0 s by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact (hε.2.trans (min_le_right _ _)).trans_lt (by linarith))).le

public theorem projectedNorm (Ω : Domain d) {p : Point d} {r : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) r E h) (z : Point (d - 1)) :
    ‖z‖ ≤ dist (dioGraphPoint p (Ω.normal p) E h z) p := by
  have hEz : inner ℝ (E z) (Ω.normal p) = 0 := by
    have hz : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
    change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hz
    rw [hg.2.1] at hz
    exact hz
  rw [dist_eq_norm, dioGraphPoint, add_sub_assoc, add_sub_cancel_left]
  have horth : inner ℝ (E z) (-(h z • Ω.normal p)) = 0 := by
    simp [inner_smul_right, hEz]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← sub_eq_add_neg, E.norm_map, norm_neg] at hsq
  nlinarith [norm_nonneg z, norm_nonneg (E z - h z • Ω.normal p), sq_nonneg ‖h z • Ω.normal p‖]

public theorem patchGeometry (Ω : Domain d) {p x : Point d} {r a L : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    {ψ : Point d → ℝ} (hp : p ∈ boundary Ω) (hr : 0 < r)
    (ha : 0 < a) (har : 3 * a ≤ r) (hxp : dist x p ≤ 2 * a)
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) r E h)
    (hL : 0 ≤ L) (hjet : ∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L)
    (hψ : tsupport ψ ⊆ Metric.ball x (a / 20)) :
    tsupport ψ ⊆ Metric.ball p (3 * a) ∧
      (dioGraphPoint p (Ω.normal p) E h '' univ) ∩ tsupport ψ ⊆
        boundary Ω ∩ Metric.ball x (a / 20) := by
  have hs : tsupport ψ ⊆ Metric.ball p (3 * a) := by
    intro y hy
    have hyx := Metric.mem_ball.mp (hψ hy)
    exact Metric.mem_ball.mpr (by linarith [dist_triangle y x p])
  refine ⟨hs, ?_⟩
  rintro y ⟨⟨z, -, rfl⟩, hy⟩
  have hzb : z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((projectedNorm Ω hg z).trans_lt (Metric.mem_ball.mp (hs hy))).trans_le har
  refine ⟨?_, hψ hy⟩
  exact (DioGraphGeometry.proof Ω p r L E h hp hr hL hg hjet).2.1 ⟨z, hzb, rfl⟩

public theorem scaled_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : Point d → E} {S : Set (Point d)}
    {N : ℕ} {a M : ℝ} (hv : SmoothNear S v) (h : ScaledDerivBound N a S M v)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (ha : 0 ≤ a) :
    SmoothNear S (L ∘ v) ∧ ScaledDerivBound N a S M (L ∘ v) := by
  obtain ⟨U, hU, hSU, hv⟩ := hv
  refine ⟨⟨U, hU, hSU, L.contDiff.comp_contDiffOn hv⟩, ?_⟩
  intro j hj x hx
  have hdiff : ContDiffAt ℝ j v x :=
    (hv.contDiffAt (hU.mem_nhds (hSU hx))).of_le (by simp)
  exact (mul_le_mul_of_nonneg_left ((L.norm_iteratedFDeriv_comp_left hdiff le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)) (pow_nonneg ha _)).trans (h j hj x hx)

public theorem surfaceAE (Ω : Domain d) : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem surfaceFinite (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  have href : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
  obtain ⟨r, hr, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hball⟩ := DomainSurfaceBall.proof Ω hd
  exact ⟨(measure_mono_ae ((surfaceAE Ω).mono fun x hx _ => hsub hx)).trans_lt
    ((hball Ω.interior Ω.normal href 0 r hr).trans_lt ENNReal.ofReal_lt_top)⟩

public theorem traceLp (Ω : Domain d) (hd : 2 ≤ d)
    {E : Type*} [NormedAddCommGroup E] {u : Point d → E}
    (hu : ContinuousOn u (boundary Ω)) (p : ℝ≥0∞) : MemLp u p (surface Ω) := by
  let : IsFiniteMeasure (surface Ω) := surfaceFinite Ω hd
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := (hc.image_of_continuousOn hu).isBounded.exists_norm_le
  have ht : MemLp u ⊤ (surface Ω) :=
    memLp_top_of_bound (hu.aestronglyMeasurable isClosed_frontier.measurableSet) M
      ((surfaceAE Ω).mono fun x hx => hM _ ⟨x, hx, rfl⟩)
  exact ht.mono_exponent le_top

private theorem centered_pair (Ω : Domain d) (hd : 2 ≤ d) {g φ : Field d m}
    (hg : ContinuousOn g (boundary Ω)) (hφ : ContinuousOn φ (boundary Ω)) :
    Integrable (fun x => inner ℝ (centerSurface Ω g x) (φ x)) (surface Ω) ∧
    (∫ x, inner ℝ (centerSurface Ω g x) (φ x) ∂surface Ω) =
      ∫ x, inner ℝ (g x) (centerSurface Ω φ x) ∂surface Ω := by
  have hgi := memLp_one_iff_integrable.mp (traceLp Ω hd hg 1)
  have hφi := memLp_one_iff_integrable.mp (traceLp Ω hd hφ 1)
  have hp := memLp_one_iff_integrable.mp (traceLp Ω hd (hg.inner (𝕜 := ℝ) hφ) 1)
  have hleft := hφi.const_inner (𝕜 := ℝ) (surfaceMean Ω g)
  have hright := hgi.inner_const (𝕜 := ℝ) (surfaceMean Ω φ)
  have hi := hp.sub hleft
  refine ⟨by simpa only [centerSurface, inner_sub_left, Pi.sub_def] using hi, ?_⟩
  simp only [centerSurface, inner_sub_left, inner_sub_right]
  rw [integral_sub hp hleft, integral_sub hp hright]
  congr 1
  rw [integral_inner hφi]
  calc
    _ = inner ℝ (surfaceMean Ω φ) (∫ x, g x ∂surface Ω) := by
      simp only [surfaceMean, real_inner_smul_left]
      rw [real_inner_comm (∫ x, φ x ∂surface Ω) (∫ x, g x ∂surface Ω)]
    _ = ∫ x, inner ℝ (surfaceMean Ω φ) (g x) ∂surface Ω := (integral_inner hgi _).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)

public theorem coord_cellJet {k : ℕ} {D : ℝ} {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ D) :
    CellJetBound k D f := by
  intro w hw x
  have he (w : List (Fin d)) (y : Point d) :
      cellDerivs w f y = iteratedFDeriv ℝ w.length f y (fun i => basis (w.get i)) := by
    induction w generalizing y with
    | nil => simp [cellDerivs]
    | cons i w ih =>
      simp only [cellDerivs, derivCoord, List.length_cons]
      rw [funext ih]
      have hdiff := ((hf.iteratedFDeriv_right (by simp) :
        ContDiff ℝ ∞ (iteratedFDeriv ℝ w.length f)).differentiable (by simp)) y
      rw [hdiff.iteratedFDeriv_succ_apply_left']
      rfl
  rw [he]
  refine le_trans ?_ (hb _ hw x)
  simpa [basis, PiLp.norm_single] using
    (iteratedFDeriv ℝ w.length f x).le_opNorm (fun i => basis (w.get i))

/-- Uniform control of a slow boundary slice by its ambient first derivative. -/
public theorem slowSlice {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (Ω : Domain d) {p : Point d} {r L D : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hp : p ∈ boundary Ω) (hr : 0 < r) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hg : BoundaryGraph Ω.interior p (Ω.normal p) r E h)
    (h₂ : ∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L)
    (h₁ : ∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ 1 h z‖ ≤ L)
    {u : Point d → E'} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x ∈ boundary Ω, ‖u x‖ ≤ D ∧ ‖fderiv ℝ u x‖ ≤ D) :
    ∀ x ∈ boundary Ω, ‖u x - u p‖ ≤ (1 + L + 2 / r) * D * dist x p := by
  intro x hx
  by_cases hxp : dist x p < r
  · let G := dioGraphPoint p (Ω.normal p) E h
    have hgeom := DioGraphGeometry.proof Ω p r L E h hp hr hL hg h₂
    obtain ⟨z, hz, rfl⟩ := hgeom.1 r hr le_rfl ⟨hx, hxp⟩
    have hG₀ : G 0 = p := by simp [G, dioGraphPoint, hg.2.2.2.1]
    have hGderiv (w : Point (d - 1)) : HasFDerivAt G
        (E.toContinuousLinearMap - (fderiv ℝ h w).smulRight (Ω.normal p)) w :=
      (E.toContinuousLinearMap.hasFDerivAt.const_add p).sub
        (((hg.2.2.1.differentiable (by simp) w).hasFDerivAt).smul_const (Ω.normal p))
    have hmap (w) (hw : w ∈ Metric.ball (0 : Point (d - 1)) r) : ‖fderiv ℝ G w‖ ≤ 1 + L := by
      rw [(hGderiv w).fderiv]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
      · simpa [ContinuousLinearMap.norm_smulRight_apply, hg.1, ← norm_iteratedFDeriv_one]
          using h₁ w hw
    have hder (w) (hw : w ∈ Metric.ball (0 : Point (d - 1)) r) :
        ‖fderiv ℝ (u ∘ G) w‖ ≤ (1 + L) * D := by
      have hd := (hu.differentiable (by simp) (G w)).hasFDerivAt.comp w
        ((hGderiv w).differentiableAt.hasFDerivAt)
      rw [hd.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [mul_comm (1 + L)]
        exact mul_le_mul ((hb _ (hgeom.2.1 ⟨w, hw, rfl⟩)).2) (hmap w hw) (norm_nonneg _) hD)
    have hmv := (convex_ball (0 : Point (d - 1)) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hu.differentiable (by simp) (G w)).comp w (hGderiv w).differentiableAt)
      hder (Metric.mem_ball_self hr) hz
    change ‖u (G z) - u (G 0)‖ ≤ _ at hmv
    rw [hG₀, sub_zero] at hmv
    exact hmv.trans ((mul_le_mul_of_nonneg_left (projectedNorm Ω hg z) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / r)) hD) dist_nonneg))
  · calc
      _ ≤ D + D := (norm_sub_le _ _).trans (add_le_add (hb x hx).1 (hb p hp).1)
      _ = (2 / r) * D * r := by field_simp; ring
      _ ≤ (1 + L + 2 / r) * D * dist x p := by
        gcongr
        · linarith
        · exact le_of_not_gt hxp

public theorem extendSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hS : IsCompact S) (hf : SmoothNear S f) :
    ∃ v : Point d → E, ContDiff ℝ ∞ v ∧ ∀ x ∈ S, f =ᶠ[𝓝 x] v := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  obtain ⟨V, hV, hSV, hVU, _⟩ := exists_open_between_and_isCompact_closure hS hU hsub
  obtain ⟨W, hW, hSW, hWV, _⟩ := exists_open_between_and_isCompact_closure hS hV hSV
  obtain ⟨ζ, hζ, _, hζs, hζone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    hV isClosed_closure hWV
  let v := fun x => ζ x • f x
  have hs : tsupport v ⊆ closure V := by
    simpa [tsupport, hζs] using tsupport_smul_subset_left ζ f
  refine ⟨v, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hζ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxs : x ∈ (tsupport v)ᶜ := fun h => hx (hVU (hs h))
      have hzero : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hxs] with y hy
        exact Function.notMem_support.mp (fun h => hy (subset_tsupport _ h))
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [hW.mem_nhds (hSW hx)] with y hy
    change f y = ζ y • f y
    rw [(hζone _).mp (subset_closure hy), one_smul]

public theorem avgBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : ‖average f‖ ≤ C := by
  have hμ := (TorusQuotientMeasure.proof d).2
  let : IsFiniteMeasure (torus d) := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  simpa [average, Measure.real, hμ] using norm_integral_le_of_norm_le_const
    (μ := torus d) (Filter.Eventually.of_forall h)

public theorem capNonneg {ε a : ℝ} (hε : 0 < ε) : 0 ≤ ratePatchWeight ε a :=
  le_min zero_le_one (div_nonneg (sq_nonneg _) hε.le)

/-- The scalar patch estimate with a slow coefficient and a separate comparison. -/
public theorem patchEstimate (Ω : Domain d) (hd : 2 ≤ d) (N : ℕ) (L α : ℝ)
    (hL : 0 ≤ L) (hα : 0 < α) (hα' : α < 1) :
    ∃ C > 0, ∀ (p : Point d) (r ε δ a D M : ℝ)
      (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
      (w U V : Point d → ℝ) (K : Point d → Point d → ℝ),
      p ∈ boundary Ω → ε ∈ Ioc 0 1 → 0 < δ → δ < 1 / 4 → ε ≤ a →
      a ≤ 1 → 3 * a ≤ r → 0 ≤ D → 0 ≤ M →
      BoundaryGraph Ω.interior p (Ω.normal p) r E h →
      (∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ 2 h z‖ ≤ L) →
      0 < dioKappa (Ω.normal p) → ε ^ (1 - δ) ≤ 2 * a * dioKappa (Ω.normal p) →
      Continuous w → tsupport w ⊆ Metric.ball p (3 * a) →
      (∀ x ∈ boundary Ω, |w x| ≤ M) → ContinuousOn U (boundary Ω) →
      ContinuousOn (fun x => K x (ε⁻¹ • x)) (boundary Ω) →
      (∀ x ∈ boundary Ω ∩ Metric.ball p (3 * a),
        |U x - K x (ε⁻¹ • x)| ≤ D * (Real.sqrt ε * bdryLog ε + ratePatchWeight ε a)) →
      (∀ x ∈ boundary Ω, ∀ θ, |K x θ| ≤ D ∧ |K x θ - K p θ| ≤ D * dist x p) →
      (∀ θ θ', |K p θ - K p θ'| ≤ D * dist θ θ') →
      TorusSmooth (K p) → CellJetBound (2 * N + d + 2) D (K p) →
      MemLp V ⊤ (surface Ω) →
      (∀ᵐ x ∂surface Ω, x ∈ Metric.ball p (3 * a) →
        |V x - average (K p)| ≤ D * dist x p ^ α) →
      (let η := w ∘ dioGraphPoint p (Ω.normal p) E h
       ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 (3 * a) ∧
         ∀ z, a ^ N * ‖iteratedFDeriv ℝ N η z‖ ≤ M) →
      Integrable (w * U) (surface Ω) ∧ Integrable (w * V) (surface Ω) ∧
      |(∫ x, w x * U x ∂surface Ω) - ∫ x, w x * V x ∂surface Ω| ≤
        C * (a ^ (d - 1) * M * D * ratePatchBudget ε a δ α N) := by
  obtain ⟨C₁, hC₁, h₁⟩ := RatePatchCompare.proof Ω 3 hd (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := RatePatchFreeze.proof Ω 3 L hd (by norm_num) hL
  obtain ⟨C₃, hC₃, h₃⟩ := RatePatchAverage.proof d N 3 hd (by norm_num)
  obtain ⟨C₄, hC₄, h₄⟩ := RatePatchReturn.proof Ω 3 L hd (by norm_num) hL
  obtain ⟨C₅, hC₅, h₅⟩ := RatePatchMean.proof Ω 3 α hd (by norm_num) hα hα'
  let C := C₁ + C₂ + C₃ + C₄ + C₅
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p r ε δ a D M E h w U V K hp hε hδ hδ' hea ha hρ hD hM hg hh hκ hκa
    hw hws hwb hU hKa hUbd hKbd hKl hK hKjet hV hmean hη
  let η := w ∘ dioGraphPoint p (Ω.normal p) E h
  have hapos := hε.1.trans_le hea
  have hcb : |average (K p)| ≤ D :=
    avgBound (f := K p) (fun θ => (hKbd p hp θ).1)
  obtain ⟨hIU, _, he₁⟩ := h₁ p ε a D M w U _ hε hea hD hM hw hws hU hKa
    (fun x hx => ⟨hwb x hx.1, hUbd x hx⟩)
  obtain ⟨_, _, he₂⟩ := h₂ p r ε a D M E h w K hp hε hea hρ ha hD hM hg hh
    hw hws hwb hKa hK.1.continuous hKbd hKl
  obtain ⟨_, _, _, he₃⟩ := h₃ (Ω.normal p) p E (K p) η ε δ a D M hg.1 hg.2.1
    hκ hε hδ hδ' hapos hκa hM hK hKjet hη.1 hη.2.1 hη.2.2
  obtain ⟨_, _, he₄⟩ := h₄ p r a M (average (K p)) E h w hp hapos hρ hM hg hh hw hws hwb
  obtain ⟨hIV, he₅⟩ := h₅ p a D M (average (K p)) w V hapos hD hM hw hws hwb hV hmean
  have hcap : a ^ 2 ≤ ratePatchWeight ε a := by
    unfold ratePatchWeight
    exact le_min (by nlinarith [hapos.le])
      ((le_div_iff₀ hε.1).2 (mul_le_of_le_one_right (sq_nonneg a) hε.2))
  have hq := capNonneg (a := a) hε.1
  have hlog : 0 ≤ Real.sqrt ε * bdryLog ε :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (show 1 ≤ 2 + ε⁻¹ by linarith [inv_nonneg.mpr (show 0 ≤ ε from hε.1.le)]))
  let e := ratePatchBudget ε a δ α N
  have hpε := Real.rpow_nonneg hε.1.le ((N : ℝ) * δ)
  have hpa := Real.rpow_nonneg hapos.le α
  have h₁e : Real.sqrt ε * bdryLog ε + ratePatchWeight ε a ≤ e := by
    dsimp [e, ratePatchBudget]; linarith
  have h₂e : ratePatchWeight ε a ≤ e := by linarith
  have h₃e : ε ^ ((N : ℝ) * δ) ≤ e := by dsimp [e, ratePatchBudget]; linarith
  have h₅e : a ^ α ≤ e := by dsimp [e, ratePatchBudget]; linarith
  have ha₀ := hapos.le
  have he₄' : |average (K p) * (∫ z, η z) - average (K p) * (∫ x, w x ∂surface Ω)| ≤
      C₄ * a ^ (d - 1) * M * D * e := by
    refine he₄.trans ?_
    gcongr
    exact hcap.trans h₂e
  have H₁ := he₁.trans (mul_le_mul_of_nonneg_left h₁e (by positivity))
  have H₂ := he₂.trans (mul_le_mul_of_nonneg_left h₂e (by positivity))
  have H₃ := he₃.trans (mul_le_mul_of_nonneg_left h₃e (by positivity))
  have H₅ := he₅.trans (mul_le_mul_of_nonneg_left h₅e (by positivity))
  refine ⟨hIU, hIV, ?_⟩
  have htel := (abs_sub_le _ _ _).trans (add_le_add H₁
    ((abs_sub_le _ _ _).trans (add_le_add H₂ ((abs_sub_le _ _ _).trans
      (add_le_add H₃ ((abs_sub_le _ _ _).trans (add_le_add he₄' H₅)))))))
  exact htel.trans_eq (by dsimp [C]; ring)

/-- A coordinate test times the partition cutoff, with its pulled-back jets. -/
public theorem pullWeight (Ω : Domain d) (N : ℕ) (L : ℝ) (J : ℕ → ℝ)
    (hL : 0 ≤ L) (hJ : ∀ j, 0 < J j) :
    ∃ C ≥ 1, ∀ (p x : Point d) (r a M : ℝ)
      (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ)
      (ψ v : Point d → ℝ),
      p ∈ boundary Ω → 0 < r → 0 < a → a ≤ 1 → 3 * a ≤ r →
      dist x p ≤ 2 * a → 0 ≤ M →
      BoundaryGraph Ω.interior p (Ω.normal p) r E h →
      (∀ j, j ≤ max 2 N → ∀ z ∈ Metric.ball 0 r, ‖iteratedFDeriv ℝ j h z‖ ≤ L) →
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Metric.ball x (a / 20) →
      (∀ y, ψ y ∈ Icc (0 : ℝ) 1) →
      (∀ j y, a ^ j * ‖iteratedFDeriv ℝ j ψ y‖ ≤ J j) →
      ContDiff ℝ ∞ v →
      ScaledDerivBound N a (boundary Ω ∩ Metric.ball x (a / 20)) M v →
      let w := ψ * v
      let η := w ∘ dioGraphPoint p (Ω.normal p) E h
      Continuous w ∧ tsupport w ⊆ Metric.ball p (3 * a) ∧
      (∀ y ∈ boundary Ω, |w y| ≤ C * M) ∧
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ Metric.ball 0 (3 * a) ∧
      ∀ z, a ^ N * ‖iteratedFDeriv ℝ N η z‖ ≤ C * M := by
  obtain ⟨C₀, hC₀, pull⟩ := DioPulledWeight.proof (d := d) N 3 L (by norm_num) hL
  let B := ∑ j ∈ Finset.range (N + 1), J j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => (hJ j).le
  refine ⟨1 + C₀ * B, by linarith [mul_nonneg hC₀.le hB], ?_⟩
  intro p x r a M E h ψ v hp hr ha ha₁ har hxp hM hg hj hψ hsupp hψ₁ hψj hv hvj
  obtain ⟨hs, hsub⟩ := patchGeometry Ω hp hr ha har hxp hg hL
    (hj 2 (le_max_left _ _)) hsupp
  have hji : ScaledDerivBound N a (tsupport ψ) B ψ := by
    intro j hj' y _
    exact (hψj j y).trans (Finset.single_le_sum (fun i _ => (hJ i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')))
  obtain ⟨hη, hηs, hηj⟩ := pull p (Ω.normal p) E h a M B ψ v ha ha₁ hB hM
    hg.1 hg.2.1 hg.2.2.1 (fun j _ hj' z hz =>
      hj j (hj'.trans (le_max_right _ _)) z (Metric.ball_subset_ball har hz))
    hψ hs hji ⟨univ, isOpen_univ, subset_univ _, hv.contDiffOn⟩
    (fun j hj' y hy => hvj j hj' y (hsub hy))
  refine ⟨hψ.continuous.mul hv.continuous, tsupport_mul_subset_left.trans hs,
    ?_, hη, hηs, fun z => (hηj N le_rfl z).trans ?_⟩
  · intro y hy
    by_cases hys : y ∈ tsupport ψ
    · have hvy := hvj 0 (Nat.zero_le _) y ⟨hy, hsupp hys⟩
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hvy
      rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hψ₁ y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hψ₁ y).2).trans
        (hvy.trans (le_mul_of_one_le_left hM (by linarith [mul_nonneg hC₀.le hB])))
    · have hz : ψ y = 0 := Function.notMem_support.mp fun hy' => hys (subset_tsupport _ hy')
      simp [hz, show 0 ≤ (1 + C₀ * B) * M by positivity]
  · nlinarith [mul_nonneg hC₀.le hB]

/-- Sum the scalar inequalities with the cover partition and the same test amplitude. -/
public theorem sumErrors {ι : Type*} [Fintype ι] (Ω : Domain d)
    (S : Finset (Point d)) (a M : Point d → ℝ) (ψ : Point d → Point d → ℝ)
    (f g : ι → Point d → ℝ) (b : Point d → ℝ) (C : ℝ)
    (hψ : ∀ x ∈ boundary Ω, (∑ s ∈ S, ψ s x) = 1)
    (h : ∀ s ∈ S, ∀ i, Integrable (ψ s * f i) (surface Ω) ∧
      Integrable (ψ s * g i) (surface Ω) ∧
      |(∫ x, ψ s x * f i x ∂surface Ω) - ∫ x, ψ s x * g i x ∂surface Ω| ≤
        C * (a s ^ (d - 1) * M s * b s)) :
    Integrable (fun x => ∑ i, f i x) (surface Ω) ∧
    Integrable (fun x => ∑ i, g i x) (surface Ω) ∧
    |(∫ x, ∑ i, f i x ∂surface Ω) - ∫ x, ∑ i, g i x ∂surface Ω| ≤
      (Fintype.card ι : ℝ) * C * ∑ s ∈ S, a s ^ (d - 1) * M s * b s := by
  classical
  have hfg (u : ι → Point d → ℝ) :
      (fun x => ∑ s ∈ S, ∑ i, (ψ s * u i) x) =ᵐ[surface Ω]
        (fun x => ∑ i, u i x) := (surfaceAE Ω).mono fun x hx => by
    simp only [Pi.mul_apply, ← Finset.mul_sum, ← Finset.sum_mul, hψ x hx, one_mul]
  have hf (s) (hs : s ∈ S) := integrable_finsetSum Finset.univ fun i _ => (h s hs i).1
  have hg (s) (hs : s ∈ S) := integrable_finsetSum Finset.univ fun i _ => (h s hs i).2.1
  refine ⟨(integrable_finsetSum S hf).congr (hfg f), (integrable_finsetSum S hg).congr (hfg g), ?_⟩
  rw [← integral_congr_ae (hfg f), ← integral_congr_ae (hfg g),
    integral_finsetSum S hf, integral_finsetSum S hg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs (G := ℝ) _ _).trans ?_
  conv_rhs => simp only [mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum (s := S)
  intro s hs
  rw [integral_finsetSum _ (fun i _ => (h s hs i).1),
    integral_finsetSum _ (fun i _ => (h s hs i).2.1), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs (G := ℝ) _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, C * (a s ^ (d - 1) * M s * b s) :=
      Finset.sum_le_sum fun i _ => (h s hs i).2.2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end RateNeumannAverage
open RateNeumannAverage

variable {d m : ℕ}

private theorem zeroAverageCont (Ω : Domain d) {g : BoundaryInput d (Fin m)} {k : ℕ}
    {D : ℝ} (hg : SmoothDatum g) (hb : RateDatumBound Ω k g D) :
    ContinuousOn (averageFlux g) (boundary Ω) := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  apply continuousOn_of_dominated (bound := fun _ => D)
  · intro x _
    exact (hg.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x hx
    exact Eventually.of_forall fun θ => by
      simpa only [norm_iteratedFDeriv_zero] using (hb.2 x hx θ).2 0 (Nat.zero_le _)
  · exact integrable_const _
  · exact Eventually.of_forall fun θ =>
      (hg.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

public theorem RateAverageZeroOrder.of_inputs (hTests : RatePatchTests.Stmt) :
    RateAverageZeroOrder.Stmt := by
  classical
  intro d m Ω H ell δ σ A W B J hd hm hEll hδ hδ' hσ hLoss hA hW hB hJ
  obtain ⟨α, hα, hα', hαexp, N, hN⟩ := orders d hδ hδ' hLoss
  let k := 2 * N + d + 2
  obtain ⟨r, Jg, hr, hr₁, hJg, chart⟩ := DomainClassCharts.proof Ω hd
  let L := ∑ j ∈ Finset.range (max 2 N + 1), Jg j
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => hJg j
  have hJL (j : ℕ) (hj : j ≤ max 2 N) : Jg j ≤ L :=
    Finset.single_le_sum (fun i _ => hJg i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨rT, Ct, hrT, hrT₁, hCt, tests⟩ := hTests Ω H ell N B hd hEll
  obtain ⟨ρ, hρ, small⟩ := smallScale (A := A) (by linarith : δ < 1)
    (lt_min hrT (by positivity : 0 < r / 3))
  obtain ⟨Cp, hCp, pull⟩ := pullWeight Ω N L J hL hJ
  obtain ⟨Ce, hCe, patch⟩ := patchEstimate Ω hd N L α hL hα hα'
  obtain ⟨Cs, hCs, summation⟩ :=
    RatePatchSum.proof d δ α σ A W N hd hδ hδ' hα hα' hσ hA hW hLoss hαexp hN
  let Cg := (1 + L + 2 / r) * 3
  have hCg : 1 ≤ Cg := by
    dsimp [Cg]
    linarith [show 0 ≤ 2 / r by positivity]
  let C := (m : ℝ) * Ce * Cp * Cg * Cs * Real.sqrt Ct
  refine ⟨k, ρ, C, hρ.1, hρ.2, ?_, ?_⟩
  · dsimp [C]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hCp' := zero_lt_one.trans_le hCp
    have hCg' := zero_lt_one.trans_le hCg
    positivity
  intro ε D g F φ P ψ hε hg hD ht
  have hε₁ : ε ∈ Ioc 0 1 := ⟨hε.1, hε.2.trans hρ.2⟩
  have hh : 0 < ε ^ (1 - δ) := Real.rpow_pos_of_pos hε.1 _
  have hea (x : Point d) : ε ≤ P.scale x := by
    refine le_trans ?_ (P.lower x)
    simpa using Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁.2 (show 1 - δ ≤ 1 by linarith)
  have hsmall (s) (hs : s ∈ P.centers) : P.scale s ≤ min rT (r / 3) :=
    (P.upper s (P.center_mem s hs)).trans (small ε hε)
  obtain ⟨hF, hFc, hFs, hφ, hpart, hψ, hB', hmoment⟩ := ht
  obtain ⟨M, _, hMt, hMsum⟩ := tests univ _ A P hh
    (fun s hs => (hsmall s hs).trans (min_le_left _ _)) hB' .conormal F φ hF hFc hFs hφ
  have hφc : ContinuousOn φ (boundary Ω) :=
    hφ.1.choose_spec.2.2.continuousOn.mono
      (frontier_subset_closure.trans hφ.1.choose_spec.2.1)
  have havg := zeroAverageCont Ω hg hD
  obtain ⟨hLim, hcen⟩ := centered_pair Ω hd havg hφc
  let v := centerSurface Ω φ
  have hv : SmoothNear (closure Ω.interior) v := by
    obtain ⟨U, hU, hsub, hφs⟩ := hφ.1
    exact ⟨U, hU, hsub, hφs.sub contDiffOn_const⟩
  obtain ⟨v', hv', hvEq⟩ := extendSmooth Ω.bounded.isCompact_closure hv
  let V (i : Fin m) (x : Point d) := averageFlux g x i
  let K (i : Fin m) (x θ : Point d) := g (x, θ) i
  let U (i : Fin m) (x : Point d) := K i x (ε⁻¹ • x)
  let f (i : Fin m) (x : Point d) := v' x i * U i x
  let q (i : Fin m) (x : Point d) := v' x i * V i x
  have projBound (i : Fin m) : ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Value m →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using PiLp.norm_apply_le x i
  have hg₀ (x) (hx : x ∈ boundary Ω) (θ) : ‖g (x, θ)‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using (hD.2 x hx θ).2 0 (Nat.zero_le _)
  have hpatch : ∀ s ∈ P.centers, ∀ i,
      Integrable (ψ s * f i) (surface Ω) ∧ Integrable (ψ s * q i) (surface Ω) ∧
      |(∫ x, ψ s x * f i x ∂surface Ω) - ∫ x, ψ s x * q i x ∂surface Ω| ≤
        (Ce * Cp * Cg * D) * (P.scale s ^ (d - 1) * M s *
          ratePatchBudget ε (P.scale s) δ α N) := by
    intro s hs i
    let a := P.scale s
    let p := P.tangentPoint s
    let π : Value m →L[ℝ] ℝ := EuclideanSpace.proj i
    have ha : 0 < a := hε.1.trans_le (hea s)
    have hD₀ := hD.1
    have ha₁ : a ≤ 1 := ((hsmall s hs).trans (min_le_left _ _)).trans hrT₁
    have har : 3 * a ≤ r := by have := (hsmall s hs).trans (min_le_right _ _); linarith
    obtain ⟨⟨hp, _⟩, hsp, hcert⟩ := P.witness s hs
    have href : InDomainClass Ω Ω.interior Ω.normal :=
      Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩
    obtain ⟨E, h, hgraph, hjet⟩ := chart Ω.interior Ω.normal href p hp
    have hLjet j (hj : j ≤ max 2 N) z (hz : z ∈ Metric.ball 0 r) :=
      (hjet j z hz).trans (hJL j hj)
    have hcert' : ε ^ (1 - δ) ≤ 2 * a * dioKappa (Ω.normal p) := by
      simpa [p, a, boundaryKappa, hp] using hcert
    have hκ : 0 < dioKappa (Ω.normal p) :=
      (pos_of_mul_pos_right (hh.trans_le hcert') (by positivity : 0 ≤ 2 * a))
    obtain ⟨hM, hSmooth, hDer⟩ := hMt s hs
    let π₁ : (Value m × Vec (Fin d × Fin m)) →L[ℝ] Value m := ContinuousLinearMap.fst ℝ _ _
    have hπ₁ : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [π₁])
    have hVsc := scaled_comp hSmooth hDer π₁ hπ₁ ha.le
    have hV'der : ScaledDerivBound N a (boundary Ω ∩ Metric.ball s (a / 20)) (M s) (π ∘ v') := by
      intro j hj x hx
      have hd' := (scaled_comp hVsc.1 hVsc.2 π (projBound i) ha.le).2 j hj x hx
      change a ^ j * ‖iteratedFDeriv ℝ j (π ∘ v) x‖ ≤ M s at hd'
      rwa [((hvEq x (frontier_subset_closure hx.1)).fun_comp π).iteratedFDeriv (𝕜 := ℝ) j
        |>.eq_of_nhds] at hd' 
    obtain ⟨hψs, hψsupp, hψ₁, hψj⟩ := hψ s hs
    let w := ψ s * (π ∘ v')
    obtain ⟨hw, hws, hwb, hη, hηs, hηj⟩ := pull p s r a (M s) E h (ψ s) (π ∘ v')
      hp hr ha ha₁ har hsp hM hgraph hLjet hψs hψsupp hψ₁ hψj (π.contDiff.comp hv') hV'der
    have hKs (x) : TorusSmooth (K i x) :=
      ⟨π.contDiff.comp (hg.1.comp (contDiff_const.prodMk contDiff_id)),
        fun θ z => congrArg π (hg.2 x θ z)⟩
    have hfast j (hj : j ≤ k) θ : ‖iteratedFDeriv ℝ j (K i p) θ‖ ≤ D := by
      have hsm : ContDiff ℝ ∞ (fun θ : Point d => g (p, θ)) :=
        hg.1.comp (contDiff_const.prodMk contDiff_id)
      exact ((π.norm_iteratedFDeriv_comp_left (hsm.contDiffAt (x := θ))
        (by simp)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (projBound i))).trans ((hD.2 p hp θ).2 j hj)
    have hslow x (hx : x ∈ boundary Ω) θ :
        ‖g (x, θ) - g (p, θ)‖ ≤ (1 + L + 2 / r) * D * dist x p :=
      slowSlice Ω hp hr hL hD.1 hgraph (hLjet 2 (le_max_left _ _))
        (hLjet 1 (by omega)) (hg.1.comp (contDiff_id.prodMk contDiff_const))
        (fun y hy => ⟨hg₀ y hy θ, (hD.2 y hy θ).1⟩) x hx
    have hmean x (hx : x ∈ boundary Ω) :
        |V i x - average (K i p)| ≤ (1 + L + 2 / r) * D * dist x p := by
      have hi (y) : Integrable (K i y) (torus d) := ((TorusSmoothData.proof d _ (hKs y)).1 []).2
      have heq (y) : V i y = average (K i y) := by
        have hyv := ((TorusSmoothData.proof d _
          ⟨hg.1.comp (contDiff_const.prodMk contDiff_id), hg.2 y⟩).1 []).2
        exact (π.integral_comp_comm hyv).symm
      rw [heq x]
      change ‖average (K i x) - average (K i p)‖ ≤ _
      rw [show average (K i x) - average (K i p) =
        average (fun θ => K i x θ - K i p θ) from (integral_sub (hi x) (hi p)).symm]
      apply avgBound
      intro θ
      exact (PiLp.norm_apply_le (g (x, θ) - g (p, θ)) i).trans (hslow x hx θ)
    have hU : Continuous (U i) :=
      π.continuous.comp (hg.1.continuous.comp (continuous_id.prodMk (continuous_const_smul _)))
    have hCgD : D ≤ Cg * D := le_mul_of_one_le_left hD.1 hCg
    have hslowC : 1 + L + 2 / r ≤ Cg := by dsimp [Cg]; linarith [show 0 ≤ 2 / r by positivity]
    have hmean' : ∀ᵐ x ∂surface Ω, x ∈ Metric.ball p (3 * a) →
        |V i x - average (K i p)| ≤ (Cg * D) * dist x p ^ α := by
      filter_upwards [surfaceAE Ω] with x hx hxball
      have hdist : dist x p ≤ 1 := (Metric.mem_ball.mp hxball).le.trans (har.trans hr₁)
      have hpow : dist x p ≤ dist x p ^ α := by
        by_cases hz : dist x p = 0
        · simp [hz, Real.zero_rpow hα.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne dist_nonneg (Ne.symm hz)) hdist hα'.le
      exact (hmean x hx).trans (by gcongr)
    obtain ⟨hi, hl, he⟩ := patch p r ε δ a (Cg * D) (Cp * M s) E h w (U i) (V i) (K i)
      hp hε₁ hδ hδ' (hea s) ha₁ har (hD.1.trans hCgD) (by positivity) hgraph
      (hLjet 2 (le_max_left _ _)) hκ hcert' hw hws hwb hU.continuousOn hU.continuousOn
      (fun x _ => by
        change |U i x - U i x| ≤ _
        have hl : 0 ≤ bdryLog ε := Real.log_nonneg (show 1 ≤ 2 + ε⁻¹ by linarith [inv_nonneg.mpr (show 0 ≤ ε from hε.1.le)])
        simp only [sub_self, abs_zero]
        exact mul_nonneg (hD.1.trans hCgD) (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hl)
          (capNonneg hε.1)))
      (fun x hx θ => ⟨(PiLp.norm_apply_le (g (x, θ)) i).trans ((hg₀ x hx θ).trans hCgD),
        (PiLp.norm_apply_le (g (x, θ) - g (p, θ)) i).trans ((hslow x hx θ).trans (by gcongr))⟩)
      (fun θ θ' => by
        rw [← Real.norm_eq_abs]
        exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ => (hKs p).1.differentiable (by simp) y)
          (fun y _ => by rw [← norm_iteratedFDeriv_one]; exact (hfast 1 (by dsimp [k]; omega) y).trans hCgD)
          (mem_univ _) (mem_univ _))
      (hKs p) (coord_cellJet (hKs p).1 fun j hj θ => (hfast j hj θ).trans hCgD)
      (traceLp Ω hd (π.continuous.comp_continuousOn havg) ⊤) hmean' ⟨hη, hηs, hηj⟩
    have hfi : ψ s * f i = w * U i := by ext x; simp [f, w, π, mul_assoc]
    have hqi : ψ s * q i = w * V i := by ext x; simp [q, w, π, mul_assoc]
    refine ⟨hfi ▸ hi, hqi ▸ hl, ?_⟩
    change |(∫ x, (ψ s * f i) x ∂surface Ω) - ∫ x, (ψ s * q i) x ∂surface Ω| ≤ _
    rw [hfi, hqi]
    exact he.trans_eq (by ring)
  obtain ⟨hfi, _, hsum⟩ := sumErrors Ω P.centers P.scale M ψ f q
    (fun s => ratePatchBudget ε (P.scale s) δ α N) (Ce * Cp * Cg * D) hpart hpatch
  have hmic : (fun x => ∑ i, f i x) =ᵐ[surface Ω]
      (fun x => inner ℝ (diagonalDatum g ε x) (v x)) := (surfaceAE Ω).mono fun x hx => by
    simp [f, U, K, PiLp.inner_apply, RCLike.inner_apply, diagonalDatum,
      ← (hvEq x (frontier_subset_closure hx)).eq_of_nhds]
  have hmac : (fun x => ∑ i, q i x) =ᵐ[surface Ω]
      (fun x => inner ℝ (averageFlux g x) (v x)) := (surfaceAE Ω).mono fun x hx => by
    simp [q, V, PiLp.inner_apply, RCLike.inner_apply, ← (hvEq x (frontier_subset_closure hx)).eq_of_nhds]
  let F₂ := normLp 2 (bulk Ω) F
  have hBsum : ∑ s ∈ P.centers, P.scale s ^ (d - 1) * M s ^ 2 ≤ (Real.sqrt Ct * F₂) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hCt.le] using hMsum
  have hBudget := summation P.centers P.scale M ε (Real.sqrt Ct * F₂) hε₁
    (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ F₂ from lpNorm_nonneg))
    (fun s hs => ⟨P.lower s, P.upper s (P.center_mem s hs), (hMt s hs).1⟩)
    P.tail hmoment hBsum
  refine ⟨hfi.congr hmic, hLim, ?_⟩
  change |(∫ x, inner ℝ (diagonalDatum g ε x) (v x) ∂surface Ω) -
    (∫ x, inner ℝ (centerSurface Ω (averageFlux g) x) (φ x) ∂surface Ω)| ≤ _
  rw [hcen, ← integral_congr_ae hmic, ← integral_congr_ae hmac]
  have hD₀ := hD.1
  have hCp₀ := zero_le_one.trans hCp
  have hCg₀ := zero_le_one.trans hCg
  refine hsum.trans ((mul_le_mul_of_nonneg_left hBudget (by positivity)).trans_eq ?_)
  simp only [Fintype.card_fin, C, F₂]
  ring

end BoundaryLayers
