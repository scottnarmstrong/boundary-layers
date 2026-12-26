/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Integration
public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphCoordinates
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.GraphFTC
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.SurfaceArea
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Trace

/-! Surface integration by parts in graph coordinates. SZ16 L556–571 and
SZ17 L1303–1304 use the skew tangential fields. -/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology Manifold

namespace BoundaryLayers

private theorem referenceClass {d : ℕ} (Ω : Domain d) :
    InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩

private theorem inner_basis {d : ℕ} (i : Fin d) (v : Point d) :
    inner ℝ (basis i) v = v i := by
  simp [basis, EuclideanSpace.inner_single_left]

private theorem sum_basis {d : ℕ} (v : Point d) : ∑ i, v i • basis i = v := by
  simpa only [basis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

private def projection {d : ℕ} (n : Point d) : Point d →L[ℝ] Point d :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n

private theorem projection_inner {d : ℕ} (n v w : Point d) :
    inner ℝ (projection n v) w = inner ℝ v (projection n w) := by
  simp only [projection, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v n, mul_comm (inner ℝ v n)]

private theorem trace_coord {d : ℕ} (A : Point d →ₗ[ℝ] Point d) :
    LinearMap.trace ℝ _ A = ∑ i, inner ℝ (basis i) (A (basis i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, inner_basis]
  rfl

private theorem surfaceDiv_trace {d : ℕ} (Ω : Domain d) (Y : Point d → Point d) (x : Point d) :
    surfaceDiv Ω Y x = LinearMap.trace ℝ _
      (((projection (Ω.normal x)).comp (fderiv ℝ Y x)).toLinearMap) := by
  rw [trace_coord]
  exact Finset.sum_congr rfl fun i _ => projection_inner _ _ _

private theorem chart_density_identity {d : ℕ} (Ω : Domain d)
    {p ν : Point d} {ρ : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior p ν ρ E h) (hρ : 0 < ρ)
    (hD : IsOpen Ω.interior)
    (hs : ∀ q ∈ boundary Ω, ‖Ω.normal q‖ = 1 ∧
      Ω.interior ⊆ halfSpace (Ω.normal q) (inner ℝ q (Ω.normal q)))
    {Y : Point d → Point d} (hY : ContDiff ℝ 1 Y)
    (ht : ∀ q ∈ boundary Ω, inner ℝ (Y q) (Ω.normal q) = 0)
    {z : Point (d - 1)} (hz : z ∈ Metric.ball 0 ρ) :
    let γ := fun y => p + E y - h y • ν
    let J := fun y => Real.sqrt (1 + ‖fderiv ℝ h y‖ ^ 2)
    let C := E.toContinuousLinearMap.adjoint
    J z * surfaceDiv Ω Y (γ z) =
      LinearMap.trace ℝ _ (fderiv ℝ (fun y => J y • C (Y (γ y))) z).toLinearMap := by
  intro γ J C
  let a := fderiv ℝ h
  let r := (InnerProductSpace.toDual ℝ (Point (d - 1))).symm (a z)
  let L (y : Point (d - 1)) := E.toContinuousLinearMap - (a y).smulRight ν
  let V := fun y => C (Y (γ y))
  let n := Ω.normal (γ z)
  let P := projection n
  have horth (w : Point (d - 1)) : inner ℝ (E w) ν = 0 := by
    have hw : E w ∈ LinearMap.range E.toLinearMap := ⟨w, rfl⟩
    change E w ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hw
    rw [hg.2.1] at hw
    exact hw
  have hCE (w : Point (d - 1)) : C (E w) = w := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact E.inner_map_map w v
  have hCν : C ν = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
    exact horth v
  have hdecomp (v : Point d) : v = E (C v) + inner ℝ v ν • ν := by
    have hv : v - inner ℝ v ν • ν ∈ LinearMap.range E.toLinearMap := by
      change v - inner ℝ v ν • ν ∈ (LinearMap.range E.toLinearMap : Set (Point d))
      rw [hg.2.1]
      change inner ℝ (v - inner ℝ v ν • ν) ν = 0
      simp [inner_sub_left, real_inner_smul_left, hg.1]
    obtain ⟨w, hw⟩ := hv
    change E w = v - inner ℝ v ν • ν at hw
    have h := congrArg C hw
    rw [hCE, map_sub, map_smul, hCν, smul_zero, sub_zero] at h
    rw [← h, hw, sub_add_cancel]
  have hfront (y : Point (d - 1)) (hy : y ∈ Metric.ball 0 ρ) :
      γ y ∈ boundary Ω := by
    have hb := abs_lt.mp (hg.2.2.2.2.2.1 y hy)
    exact (graph_frontier hD hρ hg hy ⟨by linarith [hb.1], by linarith [hb.2]⟩).2 rfl
  have hconormal (y : Point (d - 1)) (hy : y ∈ Metric.ball 0 ρ) (v : Point d) :
      J y * inner ℝ v (Ω.normal (γ y)) = a y (C v) + inner ℝ v ν := by
    have hv := graph_normal hD hρ hg hs hy (C v) (-inner ℝ v ν)
    rw [neg_smul, sub_neg_eq_add, ← hdecomp] at hv
    simpa only [sub_neg_eq_add] using hv
  have htangent (y : Point (d - 1)) (hy : y ∈ Metric.ball 0 ρ) (v : Point d)
      (hv : inner ℝ v (Ω.normal (γ y)) = 0) : L y (C v) = v := by
    have hc := hconormal y hy v
    rw [hv, mul_zero] at hc
    have ha : -(a y (C v)) = inner ℝ v ν := by linarith
    change E (C v) - a y (C v) • ν = v
    rw [sub_eq_add_neg, ← neg_smul, ha, ← hdecomp]
  have hn : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, (hs _ (hfront z hz)).1, one_pow]
  have hP (v : Point d) : P v = v - inner ℝ n v • n := rfl
  have hPorth (v : Point d) : inner ℝ (P v) n = 0 := by
    rw [hP, inner_sub_left, real_inner_smul_left, hn, mul_one, real_inner_comm v, sub_self]
  have hLCP : (L z).comp (C.comp P) = P := by
    ext1 v
    exact htangent z hz _ (hPorth v)
  have hCL (w : Point (d - 1)) : C (L z w) = w := by
    change C (E w - a z w • ν) = w
    rw [map_sub, hCE, map_smul, hCν, smul_zero, sub_zero]
  have hPL (w : Point (d - 1)) : P (L z w) = L z w := by
    have h := hconormal z hz (L z w)
    have hν : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hg.1, one_pow]
    have hb : inner ℝ (L z w) ν = -(a z w) := by
      change inner ℝ (E w - a z w • ν) ν = _
      rw [inner_sub_left, horth, real_inner_smul_left, hν, mul_one, zero_sub]
    rw [hCL, hb, add_neg_cancel] at h
    have hJ : J z ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [hP, real_inner_comm ((L z) w) n, (mul_eq_zero.mp h).resolve_left hJ, zero_smul, sub_zero]
  have hJ : 0 < J z := Real.sqrt_pos.2 (by positivity)
  have hνn : inner ℝ ν n = (J z)⁻¹ := by
    have h := hconormal z hz ν
    rw [hCν, map_zero, zero_add, real_inner_self_eq_norm_sq, hg.1, one_pow] at h
    calc
      inner ℝ ν n = (J z)⁻¹ * 1 := (eq_inv_mul_iff_mul_eq₀ hJ.ne').2 h
      _ = _ := mul_one _
  have hCn : C n = (J z)⁻¹ • r := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      real_inner_comm (E w) n,
      real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    have h := hconormal z hz (E w)
    rw [hCE, horth, add_zero] at h
    exact (eq_inv_mul_iff_mul_eq₀ hJ.ne').2 h
  have hCPν : C (P ν) = -((J z)⁻¹ * (J z)⁻¹) • r := by
    rw [hP, real_inner_comm ν n, hνn, map_sub, hCν, map_smul, hCn, smul_smul,
      zero_sub, neg_smul]
  have hγ' (y : Point (d - 1)) : HasFDerivAt γ (L y) y :=
    (E.toContinuousLinearMap.hasFDerivAt.const_add p).sub
      ((hg.2.2.1.differentiable (by simp) y).hasFDerivAt.smul_const ν)
  have ha' : DifferentiableAt ℝ a z :=
    ((hg.2.2.1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) z
  have hV' : DifferentiableAt ℝ V z :=
    (C.differentiableAt.comp z ((hY.differentiable one_ne_zero _).comp z
      (hγ' z).differentiableAt))
  let b := (fderiv ℝ a z).flip (V z)
  have hchain :
      (fderiv ℝ Y (γ z)).comp (L z) = (L z).comp (fderiv ℝ V z) - b.smulRight ν := by
    have hEq : Y ∘ γ =ᶠ[𝓝 z] (fun y => E (V y) - a y (V y) • ν) :=
      (show ∀ᶠ y in 𝓝 z, y ∈ Metric.ball 0 ρ from Metric.isOpen_ball.mem_nhds hz).mono fun y hy => by
        exact (htangent y hy _ (ht _ (hfront y hy))).symm
    have hLeft := (hY.differentiable one_ne_zero (γ z)).hasFDerivAt.comp z (hγ' z)
    have hRight := (E.toContinuousLinearMap.hasFDerivAt.comp z hV'.hasFDerivAt).sub
      ((ha'.hasFDerivAt.clm_apply hV'.hasFDerivAt).smul_const ν)
    have hRight' := hRight.congr_of_eventuallyEq (EventuallyEq.rfl (f := fun y => E (V y) - a y (V y) • ν))
    rw [← hLeft.fderiv, hEq.fderiv_eq, hRight'.fderiv]
    ext1 w
    change E (fderiv ℝ V z w) - (a z (fderiv ℝ V z w) + (fderiv ℝ a z w) (V z)) • ν =
      E (fderiv ℝ V z w) - a z (fderiv ℝ V z w) • ν - b w • ν
    dsimp only [b, ContinuousLinearMap.flip_apply]
    rw [add_smul, sub_add_eq_sub_sub]
  have htransport :
      (C.comp P).comp ((fderiv ℝ Y (γ z)).comp (L z)) =
        fderiv ℝ V z + ((J z)⁻¹ * (J z)⁻¹) • b.smulRight r := by
    rw [hchain]
    ext1 w
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul, hPL, hCL, hCPν, add_apply,
      smul_apply]
    rw [smul_smul, smul_smul, mul_neg, neg_smul, sub_neg_eq_add, mul_comm (b w)]
  have htrace : surfaceDiv Ω Y (γ z) =
      LinearMap.trace ℝ _ (fderiv ℝ V z).toLinearMap +
        ((J z)⁻¹ * (J z)⁻¹) * b r := by
    rw [surfaceDiv_trace]
    have h := LinearMap.trace_comp_comm' (L z).toLinearMap
      ((C.comp P).comp (fderiv ℝ Y (γ z))).toLinearMap
    have hl : ((L z).toLinearMap).comp ((C.comp P).comp (fderiv ℝ Y (γ z))).toLinearMap =
        (P.comp (fderiv ℝ Y (γ z))).toLinearMap := by
      ext1 w
      exact DFunLike.congr_fun hLCP _
    have hr : ((C.comp P).comp (fderiv ℝ Y (γ z))).toLinearMap.comp (L z).toLinearMap =
        ((C.comp P).comp ((fderiv ℝ Y (γ z)).comp (L z))).toLinearMap := rfl
    rw [hl, hr, htransport] at h
    simpa only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_smulRight, map_add, map_smul, smul_eq_mul,
      LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, P, n] using h.symm
  let R := (InnerProductSpace.toDual ℝ (Point (d - 1))).symm
  have hR := R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z ha'.hasFDerivAt
  let bJ := (fderiv ℝ a z).flip r
  have hJ' : HasFDerivAt J ((J z)⁻¹ • bJ) z := by
    have hf := hR.norm_sq.const_add 1
    have he : (fun y => 1 + ‖(R ∘ a) y‖ ^ 2) = (fun y => 1 + ‖a y‖ ^ 2) := by
      funext y
      rw [Function.comp_apply, R.norm_map]
    have hsqrt := (he ▸ hf).sqrt (show 1 + ‖a z‖ ^ 2 ≠ 0 by positivity)
    convert hsqrt using 1
    ext1 w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply]
    simp only [two_nsmul]
    change (J z)⁻¹ * bJ w = (1 / (2 * J z)) *
      (inner ℝ r (R (fderiv ℝ a z w)) + inner ℝ r (R (fderiv ℝ a z w)))
    rw [real_inner_comm (R (fderiv ℝ a z w)) r, InnerProductSpace.toDual_symm_apply]
    dsimp only [bJ, ContinuousLinearMap.flip_apply]
    field_simp
    ring
  have hprod := (hJ'.smul hV'.hasFDerivAt).fderiv
  change _ = LinearMap.trace ℝ _ (fderiv ℝ (J • V) z).toLinearMap
  rw [hprod, htrace]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_smulRight, map_add, map_smul, smul_eq_mul,
    LinearMap.trace_smulRight]
  have hsym := (hg.2.2.1.contDiffAt (x := z)).isSymmSndFDerivAt
    (show minSmoothness ℝ 2 ≤ ∞ by simp)
  have hb : bJ (V z) = b r := hsym.eq _ _
  rw [LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe, hb]
  field_simp

private theorem boundary_compact {d : ℕ} (Ω : Domain d) : IsCompact (boundary Ω) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier, Ω.bounded.closure.subset frontier_subset_closure⟩

private theorem surface_locallyFinite {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    IsFiniteMeasureOnCompacts (surface Ω) := by
  obtain ⟨C, _, hC⟩ := DomainSurfaceBall.proof Ω hd
  refine ⟨fun {K} hK => ?_⟩
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 1 (0 : Point d)
  exact (measure_mono hKr).trans_lt ((hC Ω.interior Ω.normal (referenceClass Ω) _ _
    (zero_lt_one.trans hr)).trans_lt ENNReal.ofReal_lt_top)

private theorem ae_boundary {d : ℕ} (Ω : Domain d) : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem surface_integrable {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    {f : Point d → ℝ} (hf : ContinuousOn f (boundary Ω)) : Integrable f (surface Ω) := by
  let := surface_locallyFinite Ω hd
  exact (hf.integrableOn_compact (μ := surface Ω) (boundary_compact Ω)).integrable_of_ae_notMem_eq_zero
    ((ae_boundary Ω).mono fun _ hx h => (h hx).elim)

private theorem smooth_continuous {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {Y : Point d → F} (hY : SmoothNear S Y) :
    ContinuousOn Y S := by
  obtain ⟨U, _, hSU, hU⟩ := hY
  exact hU.continuousOn.mono hSU

private theorem smooth_fderiv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} {Y : Point d → F} (hY : SmoothNear S Y) :
    ContinuousOn (fderiv ℝ Y) S := by
  obtain ⟨U, ho, hSU, hU⟩ := hY
  exact ((hU.fderiv_of_isOpen (m := 0) ho (by simp)).continuousOn).mono hSU

private theorem differentiable_near {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set (Point d)}
    {Y : Point d → F} (hY : SmoothNear S Y) {x : Point d} (hx : x ∈ S) :
    DifferentiableAt ℝ Y x := by
  obtain ⟨U, ho, hSU, hU⟩ := hY
  exact (hU.contDiffAt (ho.mem_nhds (hSU hx))).differentiableAt (by simp)

private theorem surfaceDiv_continuous {d : ℕ} {Ω : Domain d} {Y : Point d → Point d}
    (hY : SmoothNear (boundary Ω) Y) : ContinuousOn (surfaceDiv Ω Y) (boundary Ω) := by
  unfold surfaceDiv derivCoord
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hn : ContinuousOn Ω.normal (boundary Ω) := smooth_continuous Ω.smoothNormal
  have hp : ContinuousOn (fun x => project (Ω.normal x) (basis i)) (boundary Ω) := by
    unfold project
    exact continuousOn_const.sub ((hn.inner (𝕜 := ℝ) (continuousOn_const (c := basis i))).smul hn)
  exact hp.inner (𝕜 := ℝ) ((smooth_fderiv hY).clm_apply continuousOn_const)

private theorem surfaceDiv_outside {d : ℕ} (Ω : Domain d) (Y : Point d → Point d)
    {x : Point d} (hx : x ∉ tsupport Y) : surfaceDiv Ω Y x = 0 := by
  simp [surfaceDiv, derivCoord, fderiv_of_notMem_tsupport ℝ hx]

private theorem surfaceDiv_smul {d : ℕ} {Ω : Domain d} {u : Point d → ℝ}
    {X : Point d → Point d} {x : Point d} (hu : DifferentiableAt ℝ u x)
    (hX : DifferentiableAt ℝ X x) (ht : inner ℝ (X x) (Ω.normal x) = 0) :
    surfaceDiv Ω (fun y => u y • X y) x =
      u x * surfaceDiv Ω X x + fderiv ℝ u x (X x) := by
  simp only [surfaceDiv, derivCoord, fderiv_fun_smul hu hX, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, inner_add_right, real_inner_smul_right,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  have h (i : Fin d) : inner ℝ (project (Ω.normal x) (basis i)) (X x) = X x i := by
    rw [project, inner_sub_left, real_inner_smul_left, real_inner_comm (X x) (Ω.normal x),
      ht, mul_zero, sub_zero, inner_basis]
  simp_rw [h, mul_comm (fderiv ℝ u x _), ← smul_eq_mul]
  have he := congrArg (fderiv ℝ u x) (sum_basis (X x))
  simp only [map_sum, map_smul] at he
  rw [he]

private theorem local_surface_zero {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    {p ν : Point d} {ρ : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior p ν ρ E h) (hρ : 0 < ρ)
    (hD : IsOpen Ω.interior)
    (hs : ∀ q ∈ boundary Ω, ‖Ω.normal q‖ = 1 ∧
      Ω.interior ⊆ halfSpace (Ω.normal q) (inner ℝ q (Ω.normal q)))
    {Y : Point d → Point d} (hY : ContDiff ℝ ∞ Y) (hk : HasCompactSupport Y)
    (ht : ∀ q ∈ boundary Ω, inner ℝ (Y q) (Ω.normal q) = 0)
    (hK : tsupport Y ⊆ (inwardChart p ν E hg.1 hg.2.1) ''
      (Metric.ball 0 ρ ×ˢ Ioo (-ρ) ρ)) :
    (∫ x, surfaceDiv Ω Y x ∂surface Ω) = 0 := by
  let e := inwardChart p ν E hg.1 hg.2.1
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let B := U ×ˢ Ioo (-ρ) ρ
  let γ := fun z => p + E z - h z • ν
  let J := fun z => Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2)
  let C := E.toContinuousLinearMap.adjoint
  let W := fun z => J z • C (Y (γ z))
  let D := fun z => LinearMap.trace ℝ _ (fderiv ℝ W z).toLinearMap
  have hh : ContDiff ℝ ∞ h := hg.2.2.1
  have hγ (z : Point (d - 1)) : γ z = e (z, h z) := (inwardChart_apply _ _ _ _ _ _ _).symm
  have hclosed : IsClosed {q : Point (d - 1) × ℝ | q.2 = h q.1} :=
    isClosed_eq continuous_snd (hh.continuous.comp continuous_fst)
  have hemb : Topology.IsClosedEmbedding γ := by
    have H : Topology.IsClosedEmbedding (fun z : Point (d - 1) => (z, h z)) := by
      refine ⟨Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl)
        continuous_fst (continuous_id.prodMk hh.continuous), ?_⟩
      convert hclosed using 1
      ext q
      exact ⟨by rintro ⟨z, rfl⟩; rfl, fun hq => ⟨q.1, Prod.ext rfl hq.symm⟩⟩
    exact (show γ = e ∘ (fun z => (z, h z)) from funext hγ) ▸ e.isClosedEmbedding.comp H
  have hmeet : boundary Ω ∩ e '' B ⊆ γ '' U := by
    rintro x ⟨hx, q, hq, rfl⟩
    have hx' : p + E q.1 - q.2 • ν ∈ frontier Ω.interior := by
      rwa [← inwardChart_apply p ν E hg.1 hg.2.1]
    have h := (graph_frontier hD hρ hg hq.1 hq.2).1 hx'
    exact ⟨q.1, hq.1, by rw [hγ, ← h]⟩
  have hrestrict : (∫ x, surfaceDiv Ω Y x ∂surface Ω) =
      ∫ x in γ '' U, surfaceDiv Ω Y x ∂surface Ω := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    filter_upwards [ae_boundary Ω] with x hx hnot
    exact surfaceDiv_outside Ω Y fun hy => hnot.2 (hmeet ⟨hx, hK hy⟩)
  have harea : Measure.map γ ((volume.restrict U).withDensity
      (fun z => ENNReal.ofReal (J z))) = (surface Ω).restrict (γ '' U) :=
    GraphSurfaceArea.proof Ω.interior p ν ρ E h hd hρ hg
  have hJ : ContDiff ℝ 1 J := by
    let R := (InnerProductSpace.toDual ℝ (Point (d - 1))).symm
    have hp : ContDiff ℝ 1 (fun z => R (fderiv ℝ h z)) :=
      R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (hh.fderiv_right (by simp))
    have h := ((contDiff_const (c := (1 : ℝ))).add (hp.norm_sq (𝕜 := ℝ))).sqrt
      (fun z => show 1 + ‖R (fderiv ℝ h z)‖ ^ 2 ≠ 0 by positivity)
    simpa only [R.norm_map] using h
  have hW : ContDiff ℝ 1 W :=
    hJ.smul (C.contDiff.comp ((hY.of_le (by simp)).comp
      ((contDiff_const.add E.toContinuousLinearMap.contDiff).sub
        ((hh.of_le (by simp)).smul contDiff_const))))
  have hWK : HasCompactSupport W :=
    (hk.comp_isClosedEmbedding hemb).mono fun z hz hzero => hz (by simpa [W] using congrArg (fun v => J z • C v) hzero)
  have hWU : tsupport W ⊆ U := by
    have hpre : tsupport W ⊆ γ ⁻¹' tsupport Y :=
      closure_minimal (fun z hz => by
        change γ z ∈ tsupport Y
        by_contra hy
        exact hz (by simp [W, image_eq_zero_of_notMem_tsupport hy]))
        ((isClosed_tsupport Y).preimage hemb.continuous)
    intro z hz
    exact ((e.injective.mem_set_image).mp (hγ z ▸ hK (hpre hz))).1
  rw [hrestrict, ← harea, hemb.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hJ.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  trans ∫ z in U, D z
  · apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro z hz
    change (ENNReal.ofReal (J z)).toReal * surfaceDiv Ω Y (γ z) = _
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact chart_density_identity Ω hg hρ hD hs (hY.of_le (by simp)) ht hz
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        simp [D, fderiv_of_notMem_tsupport ℝ (show z ∉ tsupport W from fun hw => hz (hWU hw))])]
    simp only [D, trace_coord, inner_basis, ContinuousLinearMap.coe_coe]
    have hcoord (i : Fin (d - 1)) :
        ContDiff ℝ 1 (fun z => W z i) := (contDiff_euclidean.mp hW) i
    have hcomp (i : Fin (d - 1)) :
        HasCompactSupport (fun z => W z i) :=
      hWK.mono fun z hz hw => hz (by simp [hw])
    have hder (i : Fin (d - 1)) (z : Point (d - 1)) :
        (fderiv ℝ W z (basis i)) i = fderiv ℝ (fun y => W y i) z (basis i) :=
      (PiLp.proj 2 (fun _ : Fin (d - 1) => ℝ) i).hasFDerivAt.comp z
        (hW.differentiable one_ne_zero z).hasFDerivAt |>.fderiv |>.symm |>
          fun h => DFunLike.congr_fun h (basis i)
    simp_rw [hder]
    have hI (i : Fin (d - 1)) : Integrable (fun z =>
        fderiv ℝ (fun y => W y i) z (basis i)) volume :=
      (((hcoord i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        |>.integrable_of_hasCompactSupport ((hcomp i).fderiv_apply ℝ _)
    rw [integral_finsetSum _ (fun i _ => hI i)]
    simp only [fun i => integral_coordinate_derivative (hcoord i) (hcomp i) i,
      Finset.sum_const_zero]

private theorem integral_surfaceDiv_zero {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    {Y : Point d → Point d} (hY : SmoothNear (boundary Ω) Y)
    (ht : ∀ x ∈ boundary Ω, inner ℝ (Y x) (Ω.normal x) = 0) :
    (∫ x, surfaceDiv Ω Y x ∂surface Ω) = 0 := by
  classical
  obtain ⟨hD, _, _, _, hs, _⟩ := DomainClassBasic.proof Ω _ _ hd (referenceClass Ω)
  obtain ⟨ρ, _, hρ, _, _, hchart⟩ := DomainClassCharts.proof Ω hd
  have hc (p : boundary Ω) : ∃ E h, BoundaryGraph Ω.interior p.1 (Ω.normal p.1) ρ E h := by
    obtain ⟨E, h, H, _⟩ := hchart _ _ (referenceClass Ω) p.1 p.2
    exact ⟨E, h, H⟩
  choose E h hg using hc
  obtain ⟨W, hW, hBW, hYW⟩ := hY
  let e (p : boundary Ω) := inwardChart p.1 (Ω.normal p.1) (E p) (hg p).1 (hg p).2.1
  let B := Metric.ball (0 : Point (d - 1)) ρ ×ˢ Ioo (-ρ) ρ
  let U (p : boundary Ω) := e p '' B ∩ W
  have hU (p : boundary Ω) : IsOpen (U p) :=
    ((e p).isOpenMap _ (Metric.isOpen_ball.prod isOpen_Ioo)).inter hW
  have hcover : boundary Ω ⊆ ⋃ p, U p := by
    intro x hx
    refine mem_iUnion_of_mem (⟨x, hx⟩ : boundary Ω)
      ⟨⟨(0, 0), ⟨Metric.mem_ball_self hρ, by constructor <;> linarith⟩, ?_⟩, hBW hx⟩
    simp [e, inwardChart_apply]
  obtain ⟨V, hV, hBV, hVU, _⟩ :=
    exists_open_between_and_isCompact_closure (boundary_compact Ω) (isOpen_iUnion hU) hcover
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Point d)) isClosed_closure U hU hVU
  have hfinite := ψ.locallyFinite.closure.finite_nonempty_inter_compact (boundary_compact Ω)
  let pieces := hfinite.toFinset
  let P := fun p x => ψ p x • Y x
  have hPu (p) : tsupport (P p) ⊆ U p :=
    (tsupport_smul_subset_left (ψ p) Y).trans (hψ p)
  have hPs (p) : ContDiff ℝ ∞ (P p) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (P p)
    · exact (ψ p).contMDiff.contDiff.contDiffAt.smul (hYW.contDiffAt (hW.mem_nhds (hPu p hx).2))
    · exact (contDiffAt_const (c := (0 : Point d))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hPk (p) : HasCompactSupport (P p) := by
    have hK : IsCompact (e p '' (Metric.closedBall (0 : Point (d - 1)) ρ ×ˢ Icc (-ρ) ρ)) :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).image (e p).continuous
    have hB : B ⊆ Metric.closedBall (0 : Point (d - 1)) ρ ×ˢ Icc (-ρ) ρ :=
      fun _ hx => ⟨Metric.ball_subset_closedBall hx.1, hx.2.1.le, hx.2.2.le⟩
    exact hK.of_isClosed_subset (isClosed_tsupport _) fun x hx =>
      image_mono hB (hPu p hx).1
  have hPt (p) (x) (hx : x ∈ boundary Ω) : inner ℝ (P p x) (Ω.normal x) = 0 := by
    simp [P, real_inner_smul_left, ht x hx]
  have hsum (x) (hx : x ∈ boundary Ω) :
      (fun y => ∑ p ∈ pieces, P p y) =ᶠ[𝓝 x] Y := by
    have hpieces : ψ.fintsupport x ⊆ pieces := by
      intro p hp
      exact hfinite.mem_toFinset.mpr ⟨x, (ψ.mem_fintsupport_iff x p).1 hp, hx⟩
    filter_upwards [ψ.eventually_finsupport_subset x,
      (show ∀ᶠ y in 𝓝 x, y ∈ V from hV.mem_nhds (hBV hx))] with y hy hyV
    rw [show (∑ p ∈ pieces, P p y) = (∑ p ∈ pieces, ψ p y) • Y y from
      Finset.sum_smul.symm,
      ψ.sum_finsupport' y (subset_closure hyV) (hy.trans hpieces), one_smul]
  have hdiv (x) (hx : x ∈ boundary Ω) :
      surfaceDiv Ω Y x = ∑ p ∈ pieces, surfaceDiv Ω (P p) x := by
    have he := (hsum x hx).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (fun p _ => (hPs p).differentiable (by simp) x)] at he
    simp only [surfaceDiv, derivCoord, ← he, sum_apply, inner_sum]
    exact Finset.sum_comm
  calc
    (∫ x, surfaceDiv Ω Y x ∂surface Ω) =
        ∫ x, ∑ p ∈ pieces, surfaceDiv Ω (P p) x ∂surface Ω :=
      integral_congr_ae ((ae_boundary Ω).mono hdiv)
    _ = ∑ p ∈ pieces, ∫ x, surfaceDiv Ω (P p) x ∂surface Ω :=
      integral_finsetSum _ fun p _ => surface_integrable Ω hd
        (surfaceDiv_continuous ⟨univ, isOpen_univ, subset_univ _, (hPs p).contDiffOn⟩)
    _ = 0 := Finset.sum_eq_zero fun p _ =>
      local_surface_zero Ω hd (hg p) hρ hD hs (hPs p) (hPk p) (hPt p)
        ((hPu p).trans inter_subset_left)

/-- Green's formula for a smooth tangential field on the closed surface.
The density in the parameter integration is the graph area density. SZ17 L1125–1154. -/
public theorem SurfaceGreen.proof : SurfaceGreen.Stmt := by
  intro d Ω hd u X hu hX ht
  have hy : SmoothNear (boundary Ω) (fun x => u x • X x) := by
    obtain ⟨U, hU, huU, huC⟩ := hu
    obtain ⟨V, hV, hXV, hXC⟩ := hX
    exact ⟨U ∩ V, hU.inter hV, fun _ hx => ⟨huU hx, hXV hx⟩,
      (huC.mono inter_subset_left).smul (hXC.mono inter_subset_right)⟩
  have h := integral_surfaceDiv_zero Ω hd hy fun x hx => by
    simp [real_inner_smul_left, ht x hx]
  have hf : Integrable (fun x => u x * surfaceDiv Ω X x) (surface Ω) :=
    surface_integrable Ω hd ((smooth_continuous hu).mul (surfaceDiv_continuous hX))
  have hg := surface_integrable Ω hd ((smooth_fderiv hu).clm_apply (smooth_continuous hX))
  refine ⟨hf, hg, ?_⟩
  have he : (fun x => surfaceDiv Ω (fun y => u y • X y) x) =ᵐ[surface Ω]
      (fun x => u x * surfaceDiv Ω X x + fderiv ℝ u x (X x)) :=
    (ae_boundary Ω).mono fun x hx =>
      surfaceDiv_smul (differentiable_near hu hx) (differentiable_near hX hx) (ht x hx)
  have hh := (integral_congr_ae he).symm.trans h
  rw [integral_add hf hg] at hh
  exact eq_neg_of_add_eq_zero_left hh


private theorem tangent_orthogonal {d : ℕ} (n : Point d) (i j : Fin d) :
    inner ℝ (tangent n i j) n = 0 := by
  simp only [tangent, inner_sub_left, real_inner_smul_left, inner_basis]
  ring

private theorem tangent_div_zero {d : ℕ} {Ω : Domain d} {N : Point d → Point d}
    {x : Point d} (i j : Fin d) (hN : DifferentiableAt ℝ N x) (hn : N x = Ω.normal x)
    (hsym : ∀ v w, inner ℝ (fderiv ℝ N x v) w = inner ℝ (fderiv ℝ N x w) v)
    (hzero : fderiv ℝ N x (N x) = 0) :
    surfaceDiv Ω (fun y => tangent (N y) i j) x = 0 := by
  let A := fderiv ℝ N x
  let P := projection (Ω.normal x)
  let ev (k : Fin d) : Point d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) k
  let L (k : Fin d) := (ev k).comp A
  have hA (k : Fin d) : A (P (basis k)) = A (basis k) := by
    change A (basis k - inner ℝ (Ω.normal x) (basis k) • Ω.normal x) = _
    rw [← hn, map_sub, map_smul, hzero, smul_zero, sub_zero]
  have hc (k : Fin d) : HasFDerivAt (fun y => N y k) (L k) x := by
    change HasFDerivAt (ev k ∘ N) (L k) x
    exact (ev k).hasFDerivAt.comp x hN.hasFDerivAt
  have hder :
      fderiv ℝ (fun y => tangent (N y) i j) x =
        (L i).smulRight (basis j) - (L j).smulRight (basis i) :=
    (((hc i).smul_const (basis j)).sub ((hc j).smul_const (basis i))).fderiv
  have hcomp (a b : Fin d) :
      (P.comp ((L a).smulRight (basis b))).toLinearMap =
        ((L a).toLinearMap).smulRight (P (basis b)) := by
    ext1 w
    exact P.map_smul _ _
  rw [surfaceDiv_trace, hder]
  change LinearMap.trace ℝ _ (P.comp
    ((L i).smulRight (basis j) - (L j).smulRight (basis i))).toLinearMap = 0
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_sub, map_sub, hcomp, hcomp,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change (A (P (basis j))) i - (A (P (basis i))) j = 0
  rw [hA, hA, ← inner_basis i, ← inner_basis j, real_inner_comm (A (basis j)) (basis i),
    real_inner_comm (A (basis i)) (basis j), hsym, sub_self]

/-- The smooth signed-depth gradient has the boundary values of the outward
normal. Its symmetric derivative kills the normal by the unit norm identity. -/
private theorem signed_normal_extension (hcollar : SignedCollarCoordinates.Stmt)
    {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ N : Point d → Point d, SmoothNear (boundary Ω) N ∧ EqOn N Ω.normal (boundary Ω) ∧
      ∀ x ∈ boundary Ω,
        (∀ v w, inner ℝ (fderiv ℝ N x v) w = inner ℝ (fderiv ℝ N x w) v) ∧
        fderiv ℝ N x (N x) = 0 := by
  obtain ⟨ρ, C, hρ, _, h⟩ := hcollar Ω hd
  let S := signedCollar Ω.interior ρ
  obtain ⟨t, π, hS, ht, _, hray, hall, _⟩ := h Ω.interior Ω.normal (referenceClass Ω)
  let R := (InnerProductSpace.toDual ℝ (Point d)).symm
  let N := fun x => -R (fderiv ℝ t x)
  have hNs : ContDiffOn ℝ ∞ N S :=
    (R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (ht.fderiv_of_isOpen hS (by simp))).neg
  have hboundary (x) (hx : x ∈ boundary Ω) : x ∈ S ∧ π x = x := by
    have h := hray x hx 0 ⟨by linarith, hρ⟩
    simpa only [collarPoint, zero_smul, sub_zero] using And.intro h.1 h.2.1
  have hmem : boundary Ω ⊆ S := fun x hx => (hboundary x hx).1
  have hEq : EqOn N Ω.normal (boundary Ω) := by
    intro x hx
    apply ext_inner_right ℝ
    intro v
    obtain ⟨hxs, hπ⟩ := hboundary x hx
    obtain ⟨_, _, _, _, _, _, hgrad⟩ := hall x hxs
    change inner ℝ (-R (fderiv ℝ t x)) v = _
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, hgrad, hπ, neg_neg]
  refine ⟨N, ⟨S, hS, hmem, hNs⟩, hEq, fun x hx => ?_⟩
  have hnh : S ∈ 𝓝 x := hS.mem_nhds (hmem hx)
  have ht' := ht.contDiffAt hnh
  have hfd : DifferentiableAt ℝ (fderiv ℝ t) x :=
    (ht'.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hN' := (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hfd.hasFDerivAt).neg
  have hNd : HasFDerivAt N (-R.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ t) x)) x := hN'
  have hsym : ∀ v w, inner ℝ (fderiv ℝ N x v) w = inner ℝ (fderiv ℝ N x w) v := by
    intro v w
    rw [hNd.fderiv]
    change inner ℝ (-R (fderiv ℝ (fderiv ℝ t) x v)) w =
      inner ℝ (-R (fderiv ℝ (fderiv ℝ t) x w)) v
    simp only [inner_neg_left, R, InnerProductSpace.toDual_symm_apply]
    exact congrArg Neg.neg ((ht'.isSymmSndFDerivAt (by simp)).eq v w)
  refine ⟨hsym, ?_⟩
  have hconst : (fun y => ‖N y‖ ^ 2) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [(show ∀ᶠ y in 𝓝 x, y ∈ S from hnh)] with y hy
    obtain ⟨_, _, _, _, _, hunit, _⟩ := hall y hy
    simp [N, R.norm_map, hunit]
  have hdNorm := hNd.differentiableAt.hasFDerivAt.norm_sq
  have hnorm (v : Point d) : inner ℝ (N x) (fderiv ℝ N x v) = 0 := by
    have he := hconst.fderiv_eq (𝕜 := ℝ)
    rw [hdNorm.fderiv, fderiv_fun_const] at he
    have hh := DFunLike.congr_fun he v
    simp only [two_nsmul] at hh
    change inner ℝ (N x) (fderiv ℝ N x v) + inner ℝ (N x) (fderiv ℝ N x v) = 0 at hh
    linarith
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left, hsym, real_inner_comm (N x) (fderiv ℝ N x w), hnorm]

/-- Surface integration by parts for the skew tangential derivatives.
SZ16 L559–571. -/
public theorem TangentialGreen.of_inputs (hcollar : SignedCollarCoordinates.Stmt) :
    TangentialGreen.Stmt := by
  intro d m Ω hd i j u v hu hv
  obtain ⟨N, hN, hn, hder⟩ := signed_normal_extension hcollar Ω hd
  let X := fun x => tangent (N x) i j
  let T := fun x => tangent (Ω.normal x) i j
  have hX : SmoothNear (boundary Ω) X := by
    obtain ⟨U, ho, hBU, hNU⟩ := hN
    have hcoord (k : Fin d) : ContDiffOn ℝ ∞ (fun x => N x k) U := by
      let ev : Point d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) k
      exact ev.contDiff.fun_comp_contDiffOn hNU
    exact ⟨U, ho, hBU, ((hcoord i).smul contDiffOn_const).sub ((hcoord j).smul contDiffOn_const)⟩
  have ht : ∀ x ∈ boundary Ω, inner ℝ (X x) (Ω.normal x) = 0 := fun x hx => by
    change inner ℝ (tangent (N x) i j) (Ω.normal x) = 0
    rw [hn hx]
    exact tangent_orthogonal _ _ _
  have hzero (x) (hx : x ∈ boundary Ω) : surfaceDiv Ω X x = 0 :=
    tangent_div_zero i j (differentiable_near hN hx) (hn hx) (hder x hx).1 (hder x hx).2
  have hXT : EqOn X T (boundary Ω) := fun x hx => by simp [X, T, hn hx]
  let w := fun x => inner ℝ (u x) (v x)
  have hw : SmoothNear (boundary Ω) w := by
    obtain ⟨U, hU, huU, huC⟩ := hu
    obtain ⟨V, hV, hvV, hvC⟩ := hv
    exact ⟨U ∩ V, hU.inter hV, fun _ hx => ⟨huU hx, hvV hx⟩,
      (huC.mono inter_subset_left).inner ℝ (hvC.mono inter_subset_right)⟩
  obtain ⟨_, _, he⟩ := SurfaceGreen.proof Ω hd w X hw hX ht
  have hInt : (∫ x, fderiv ℝ w x (X x) ∂surface Ω) = 0 := by
    have hz : (∫ x, w x * surfaceDiv Ω X x ∂surface Ω) = 0 :=
      integral_eq_zero_of_ae ((ae_boundary Ω).mono fun x hx => by simp [hzero x hx])
    rw [hz] at he
    exact neg_eq_zero.mp he.symm
  have hTcont : ContinuousOn T (boundary Ω) := (smooth_continuous hX).congr hXT.symm
  let f := fun x => inner ℝ (fderiv ℝ u x (T x)) (v x)
  let g := fun x => inner ℝ (u x) (fderiv ℝ v x (T x))
  have hf : Integrable f (surface Ω) :=
    surface_integrable Ω hd (((smooth_fderiv hu).clm_apply hTcont).inner (𝕜 := ℝ) (smooth_continuous hv))
  have hg : Integrable g (surface Ω) :=
    surface_integrable Ω hd ((smooth_continuous hu).inner (𝕜 := ℝ) ((smooth_fderiv hv).clm_apply hTcont))
  refine ⟨hf, hg, ?_⟩
  have hdw : (fun x => fderiv ℝ w x (X x)) =ᵐ[surface Ω] (fun x => f x + g x) := by
    filter_upwards [ae_boundary Ω] with x hx
    change fderiv ℝ (fun y => inner ℝ (u y) (v y)) x (X x) = _
    rw [fderiv_inner_apply ℝ (differentiable_near hu hx) (differentiable_near hv hx), hXT hx]
    exact add_comm _ _
  rw [integral_congr_ae hdw, integral_add hf hg] at hInt
  exact eq_neg_of_add_eq_zero_left hInt

end BoundaryLayers
