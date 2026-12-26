/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.HigherExpansion
import BoundaryLayers.Proofs.Rate.HigherRate.RateHigherPrimitiveData
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The effective Neumann equation and conormal of SZ16 L3495–3506, L3708–3724
and L3744–3763. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers
namespace HigherRateAux

variable {d m : ℕ}

public theorem referenceClass (Ω : Domain d) : InDomainClass Ω Ω.interior Ω.normal :=
  Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], fun x _ => by simp⟩

public theorem finiteSurface (Ω : Domain d) (hd : 2 ≤ d) : IsFiniteMeasure (surface Ω) := by
  obtain ⟨_, _, hb⟩ := RatePatchGeometry.surface_ball_bound Ω hd
  exact RatePatchGeometry.surface_finite Ω hb

public theorem finiteBulk (Ω : Domain d) : IsFiniteMeasure (bulk Ω) :=
  isFiniteMeasure_restrict.mpr Ω.bounded.measure_lt_top.ne

private theorem aeBoundary (Ω : Domain d) : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem boundaryCompact (Ω : Domain d) : IsCompact (boundary Ω) :=
  (closureCompact Ω).of_isClosed_subset isClosed_frontier frontier_subset_closure

private theorem normalUnit (Ω : Domain d) {x : Point d} (hx : x ∈ boundary Ω) :
    ‖Ω.normal x‖ = 1 := by
  obtain ⟨_, _, _, hn⟩ := Ω.definingFunction
  exact (hn x hx).2.1

private def scalarEval {ι : Type*} [Fintype ι] (a : ι) :
    Vec ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) a

private theorem normVec {ι : Type*} [Fintype ι] (v : Vec ι) :
    ‖v‖ ≤ ∑ a, ‖v a‖ := by
  classical
  have hv : v = ∑ a, EuclideanSpace.single a (v a) := by
    apply PiLp.ext
    intro a
    simp only [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single, PiLp.single_apply]
    simp
  calc
    ‖v‖ = ‖∑ a, EuclideanSpace.single a (v a)‖ := congrArg norm hv
    _ ≤ ∑ a, ‖EuclideanSpace.single a (v a)‖ := norm_sum_le _ _
    _ = _ := by simp [EuclideanSpace.single, PiLp.norm_single]

private theorem surfaceTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Domain d} {f : Point d → E} (hf : ContinuousOn f (boundary Ω)) :
    MemLp f ⊤ (surface Ω) := by
  obtain ⟨B, hB⟩ := (boundaryCompact Ω).bddAbove_image hf.norm
  exact memLp_top_of_bound (hf.aestronglyMeasurable isClosed_frontier.measurableSet) B
    ((aeBoundary Ω).mono fun x hx => hB (mem_image_of_mem _ hx))

private theorem smoothOnBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Domain d} {f : Point d → E} (hf : SmoothNear (boundary Ω) f) :
    ContinuousOn f (boundary Ω) := by
  obtain ⟨U, _, hh, hs⟩ := hf
  exact hs.continuousOn.mono hh

private theorem atBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Domain d} {f : Point d → E} (hf : SmoothNear (boundary Ω) f)
    {x : Point d} (hx : x ∈ boundary Ω) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hb, hs⟩ := hf
  exact hs.contDiffAt (hU.mem_nhds (hb hx))

private theorem inner_basis (i : Fin d) (x : Point d) :
    inner ℝ (basis i) x = x i := by simp [basis, EuclideanSpace.inner_single_left]

private theorem sum_basis (x : Point d) : (∑ i, x i • basis i) = x := by
  classical
  apply PiLp.ext
  intro i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, basis,
    EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  simp

private theorem tangentOrthogonal (n : Point d) (i j : Fin d) :
    inner ℝ (tangent n i j) n = 0 := by
  simp only [tangent, inner_sub_left, real_inner_smul_left, inner_basis]
  ring

private theorem tangentSmoothOn {U : Set (Point d)} {n : Point d → Point d}
    (hn : ContDiffOn ℝ ∞ n U) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => tangent (n x) i j) U := by
  have hs (a : Fin d) : ContDiffOn ℝ ∞ (fun x => n x a) U :=
    (scalarEval a).contDiff.comp_contDiffOn hn
  exact ((hs i).smul (contDiffOn_const (c := basis j))).sub
    ((hs j).smul (contDiffOn_const (c := basis i)))

private theorem divTangentSmooth (Ω : Domain d) (i j : Fin d) :
    SmoothNear (boundary Ω) (surfaceDiv Ω (fun x => tangent (Ω.normal x) i j)) := by
  obtain ⟨U, hU, hB, hn⟩ := Ω.smoothNormal
  refine ⟨U, hU, hB, ?_⟩
  unfold surfaceDiv project derivCoord
  apply ContDiffOn.sum
  intro k _
  exact (contDiffOn_const.sub ((hn.inner ℝ contDiffOn_const).smul hn)).inner ℝ
    (((tangentSmoothOn hn i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)

private theorem divTangentZero (Ω : Domain d) (hd : 2 ≤ d) (i j : Fin d) :
    ∀ᵐ x ∂surface Ω, surfaceDiv Ω (fun y => tangent (Ω.normal y) i j) x = 0 := by
  let T := fun x => tangent (Ω.normal x) i j
  let f := surfaceDiv Ω T
  have hf : SmoothNear (boundary Ω) f := divTangentSmooth Ω i j
  obtain ⟨U, hU, hB, hn⟩ := Ω.smoothNormal
  have hT : SmoothNear (boundary Ω) T := ⟨U, hU, hB, tangentSmoothOn hn i j⟩
  obtain ⟨hi, _, he⟩ := SurfaceGreen.proof Ω hd f T hf hT (fun x _ =>
    tangentOrthogonal (Ω.normal x) i j)
  let w : Field d 1 := fun x => vec fun _ => f x
  let oneField : Field d 1 := fun _ => vec fun _ => 1
  have hw : SmoothNear (boundary Ω) w := by
    obtain ⟨V, ho, hsub, h⟩ := hf
    exact ⟨V, ho, hsub, contDiffOn_euclidean.2 fun _ => h⟩
  obtain ⟨_, _, ht⟩ := TangentialGreen.proof Ω hd i j w oneField hw
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hwder (x : Point d) (hx : x ∈ boundary Ω) :
      inner ℝ (fderiv ℝ w x (T x)) (oneField x) = fderiv ℝ f x (T x) := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ (vec (fun _ : Fin 1 => 1))
    have hfw : w = L ∘ f := by
      funext y
      apply PiLp.ext
      intro a
      change f y = f y * 1
      ring
    rw [hfw, (L.hasFDerivAt.comp x ((atBoundary hf hx).differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [L, oneField, PiLp.inner_apply, vec]
  change (∫ x, inner ℝ (fderiv ℝ w x (T x)) (oneField x) ∂surface Ω) =
    -(∫ x, inner ℝ (w x) (fderiv ℝ (fun _ => vec fun _ : Fin 1 => 1) x (T x)) ∂surface Ω) at ht
  have ht₀ : (∫ x, fderiv ℝ f x (T x) ∂surface Ω) = 0 := by
    rw [← integral_congr_ae ((aeBoundary Ω).mono hwder)]
    simpa using ht
  change (∫ x, f x * f x ∂surface Ω) = -(∫ x, fderiv ℝ f x (T x) ∂surface Ω) at he
  rw [ht₀, neg_zero] at he
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x)) hi).mp he
  exact hzero.mono fun x hx => mul_self_eq_zero.mp hx

private theorem divProduct {Ω : Domain d} {X : Point d → Point d} {a : Point d → ℝ}
    {x : Point d} (ha : DifferentiableAt ℝ a x) (hX : DifferentiableAt ℝ X x)
    (ht : inner ℝ (X x) (Ω.normal x) = 0) :
    surfaceDiv Ω (fun y => a y • X y) x =
      a x * surfaceDiv Ω X x + fderiv ℝ a x (X x) := by
  simp only [surfaceDiv, derivCoord, fderiv_fun_smul ha hX, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, inner_add_right,
    real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h (i : Fin d) : inner ℝ (project (Ω.normal x) (basis i)) (X x) = X x i := by
    rw [project, inner_sub_left, real_inner_smul_left, real_inner_comm (X x) (Ω.normal x),
      ht, mul_zero, sub_zero, inner_basis]
  simp_rw [h, mul_comm (fderiv ℝ a x _), ← smul_eq_mul]
  have he := congrArg (fderiv ℝ a x) (sum_basis (X x))
  simp only [map_sum, map_smul] at he
  exact congrArg (_ + ·) he

private theorem tangentialPairComponent {Ω : Domain d} (hd : 2 ≤ d)
    {gbar : Point d → Vec (NeumannIndex d m)}
    {D : Point d → Vec (NeumannIndex d m × Fin d)}
    (hD : TangentialGradient Ω gbar D) {φ : Field d m}
    (hφ : SmoothNear (closure Ω.interior) φ) (i j : Fin d) (α : Fin m) :
    let T := fun x => tangent (Ω.normal x) i j
    let f := fun x => gbar x (i, j, α) * fderiv ℝ φ x (T x) α
    let g := fun x => inner ℝ (row (D x) (i, j, α)) (T x) * φ x α
    Integrable f (surface Ω) ∧ Integrable g (surface Ω) ∧
      (∫ x, g x ∂surface Ω) = -(∫ x, f x ∂surface Ω) := by
  dsimp only
  let T := fun x => tangent (Ω.normal x) i j
  let a := fun x => φ x α
  let X := fun x => a x • T x
  obtain ⟨U, hU, hB, hn⟩ := Ω.smoothNormal
  obtain ⟨V, hV, hK, hp⟩ := hφ
  have haS : ContDiffOn ℝ ∞ a V := (scalarEval α).contDiff.comp_contDiffOn hp
  have hX : SmoothNear (boundary Ω) X :=
    ⟨U ∩ V, hU.inter hV, fun _ hx => ⟨hB hx, hK (frontier_subset_closure hx)⟩,
      (haS.mono inter_subset_right).smul (tangentSmoothOn (hn.mono inter_subset_left) i j)⟩
  obtain ⟨Y, hY, W, hW, hBW, hYX⟩ := localizeSmooth (boundaryCompact Ω) hX
  have hproj : EqOn (tangentField Ω Y) X W := by
    intro x hx
    change project (Ω.normal x) (Y x) = X x
    rw [hYX hx, project]
    have hz : inner ℝ (Ω.normal x) (X x) = 0 := by
      rw [real_inner_comm]
      simp [X, real_inner_smul_left, T, tangentOrthogonal]
    simp [hz]
  obtain ⟨hf, hg, he⟩ := hD.2.2.2 (i, j, α) Y hY
  have eqF : (fun x => gbar x (i, j, α) * surfaceDiv Ω (tangentField Ω Y) x) =ᵐ[surface Ω]
      (fun x => gbar x (i, j, α) * fderiv ℝ φ x (T x) α) := by
    filter_upwards [aeBoundary Ω, divTangentZero Ω hd i j] with x hx hz
    have hder := (show tangentField Ω Y =ᶠ[𝓝 x] X from
      Filter.mem_of_superset (hW.mem_nhds (hBW hx)) hproj).fderiv_eq (𝕜 := ℝ)
    have hdiff := (hp.contDiffAt (hV.mem_nhds (hK (frontier_subset_closure hx)))).differentiableAt (by simp)
    have ha : HasFDerivAt a ((scalarEval α).comp (fderiv ℝ φ x)) x :=
      (scalarEval α).hasFDerivAt.comp x hdiff.hasFDerivAt
    have ht : DifferentiableAt ℝ T x :=
      ((tangentSmoothOn hn i j).contDiffAt (hU.mem_nhds (hB hx))).differentiableAt (by simp)
    have hs : surfaceDiv Ω (tangentField Ω Y) x = surfaceDiv Ω X x := by
      simp only [surfaceDiv, derivCoord, hder]
    have hprod := divProduct ha.differentiableAt ht (tangentOrthogonal (Ω.normal x) i j)
    have hzT : surfaceDiv Ω T x = 0 := hz
    rw [hs, show surfaceDiv Ω X x = a x * surfaceDiv Ω T x + fderiv ℝ a x (T x) from hprod,
      hzT, mul_zero, zero_add, ha.fderiv]
    rfl
  have eqG : (fun x => inner ℝ (row (D x) (i, j, α)) (tangentField Ω Y x)) =ᵐ[surface Ω]
      (fun x => inner ℝ (row (D x) (i, j, α)) (T x) * φ x α) := by
    filter_upwards [aeBoundary Ω] with x hx
    rw [hproj (hBW hx)]
    exact (real_inner_smul_right ..).trans (mul_comm _ _)
  refine ⟨hf.congr eqF, hg.congr eqG, ?_⟩
  rw [integral_congr_ae eqF, integral_congr_ae eqG] at he
  linarith

private def tangentialConormal (Ω : Domain d)
    (D : Point d → Vec (NeumannIndex d m × Fin d)) : Field d m :=
  fun x => vec fun α => ∑ i, ∑ j, inner ℝ (row (D x) (i, j, α)) (tangent (Ω.normal x) i j)

private theorem tangentialPair {Ω : Domain d} (hd : 2 ≤ d)
    {gbar : Point d → Vec (NeumannIndex d m)}
    {D : Point d → Vec (NeumannIndex d m × Fin d)}
    (hD : TangentialGradient Ω gbar D) {φ : Field d m}
    (hφ : SmoothNear (closure Ω.interior) φ) :
    Integrable (fun x => inner ℝ (tangentialConormal Ω D x) (φ x)) (surface Ω) ∧
      fluxPairing Ω (tangentialConormal Ω D) φ = neumannBoundary Ω 0 gbar φ := by
  classical
  let f (i j : Fin d) (α : Fin m) (x : Point d) :=
    gbar x (i, j, α) * fderiv ℝ φ x (tangent (Ω.normal x) i j) α
  let g (i j : Fin d) (α : Fin m) (x : Point d) :=
    inner ℝ (row (D x) (i, j, α)) (tangent (Ω.normal x) i j) * φ x α
  have h (i j α) := tangentialPairComponent hd hD hφ i j α
  have hiF (i j α) : Integrable (f i j α) (surface Ω) := (h i j α).1
  have hiG (i j α) : Integrable (g i j α) (surface Ω) := (h i j α).2.1
  have hg : (fun x => inner ℝ (tangentialConormal Ω D x) (φ x)) =
      (fun x => ∑ i, ∑ j, ∑ α, g i j α x) := by
    funext x
    simp only [tangentialConormal, PiLp.inner_apply, vec, Real.inner_apply,
      Finset.sum_mul, g]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  refine ⟨?_, ?_⟩
  · rw [hg]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun α _ => hiG i j α
  · unfold fluxPairing neumannBoundary
    rw [hg]
    simp only [Pi.zero_apply, inner_zero_left, integral_zero, zero_sub]
    change (∫ x, ∑ i, ∑ j, ∑ α, g i j α x ∂surface Ω) =
      -(∫ x, ∑ i, ∑ j, ∑ α, f i j α x ∂surface Ω)
    have hsum (b : Fin d → Fin d → Fin m → Point d → ℝ)
        (hb : ∀ i j α, Integrable (b i j α) (surface Ω)) :
        (∫ x, ∑ i, ∑ j, ∑ α, b i j α x ∂surface Ω) =
          ∑ i, ∑ j, ∑ α, ∫ x, b i j α x ∂surface Ω := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun α _ => hb i j α)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun α _ => hb i j α)]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun α _ => hb i j α
    rw [hsum g hiG, hsum f hiF, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ => (h i j α).2.2

private theorem derivCoordOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Point d)} (hU : IsOpen U) {w : Point d → E} (hw : ContDiffOn ℝ ∞ w U)
    (i : Fin d) : ContDiffOn ℝ ∞ (derivCoord i w) U :=
  (hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem higherSourceOn {c : Fin d → Fin d → Fin d → Block m}
    {u : Field d m} {U : Set (Point d)} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (higherSource c u) U := by
  apply contDiffOn_euclidean.2
  intro α
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro l _
  apply ContDiffOn.sum
  intro β _
  exact contDiffOn_const.mul ((scalarEval β).contDiff.comp_contDiffOn
    (derivCoordOn hU (derivCoordOn hU (derivCoordOn hU hu l) i) k))

private theorem meanFluxOn {A : Coeff d m} {χ : Corrector d m} {Φ : FluxPotential d m}
    {ψ : SecondCorrector d m} {u : Field d m} {U : Set (Point d)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (rateHigherMeanFlux A χ Φ ψ u) U := by
  apply contDiffOn_euclidean.2
  rintro ⟨i, α⟩
  change ContDiffOn ℝ ∞ (fun x => ∑ k, ∑ l, ∑ β,
    thirdOrderCoefficient A χ Φ ψ k i l α β * derivCoord k (derivCoord l u) x β) U
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro l _
  apply ContDiffOn.sum
  intro β _
  exact contDiffOn_const.mul ((scalarEval β).contDiff.comp_contDiffOn
    (derivCoordOn hU (derivCoordOn hU hu l) k))

private theorem coordDerivative {ι : Type*} [Fintype ι]
    {f : Point d → Vec ι} {x : Point d} (hf : DifferentiableAt ℝ f x) (i : Fin d) (a : ι) :
    derivCoord i f x a = fderiv ℝ (fun y => f y a) x (basis i) := by
  have h := ((scalarEval a).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun h (basis i)).symm

private theorem derivSwap {w : Field d m} {x : Point d} (hw : ContDiffAt ℝ ∞ w x)
    (i k : Fin d) : derivCoord i (derivCoord k w) x = derivCoord k (derivCoord i w) x := by
  let L (a : Fin d) := ContinuousLinearMap.apply ℝ (Value m) (basis a)
  have hf := (hw.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h (a : Fin d) : fderiv ℝ (derivCoord a w) x = (L a).comp (fderiv ℝ (fderiv ℝ w) x) :=
    ((L a).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  unfold derivCoord at *
  rw [h, h]
  exact (hw.isSymmSndFDerivAt (by simp)).eq (basis i) (basis k)

private theorem meanSource {A : Coeff d m} {χ : Corrector d m} {Φ : FluxPotential d m}
    {ψ : SecondCorrector d m} {u : Field d m} {U : Set (Point d)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) :
    EqOn (-fluxDiv (rateHigherMeanFlux A χ Φ ψ u))
      (higherSource (thirdOrderCoefficient A χ Φ ψ) u) U := by
  intro x hx
  let G := rateHigherMeanFlux A χ Φ ψ u
  let c := thirdOrderCoefficient A χ Φ ψ
  let F (i k l : Fin d) (α β : Fin m) (y : Point d) :=
    c k i l α β * derivCoord k (derivCoord l u) y β
  have hdiff (k l : Fin d) : DifferentiableAt ℝ (derivCoord k (derivCoord l u)) x :=
    ((derivCoordOn hU (derivCoordOn hU hu l) k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hF (i k l α β) : DifferentiableAt ℝ (F i k l α β) x :=
    ((scalarEval β).differentiableAt.comp x (hdiff k l)).const_mul _
  have hrow (i : Fin d) : DifferentiableAt ℝ (fluxRow G i) x := by
    have h := (meanFluxOn (A := A) (χ := χ) (Φ := Φ) (ψ := ψ) hU hu)
    have hs : ContDiffOn ℝ ∞ (fluxRow G i) U :=
      contDiffOn_euclidean.2 fun α => contDiffOn_euclidean.1 h (i, α)
    exact (hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hder (i : Fin d) (α : Fin m) :
      derivCoord i (fluxRow G i) x α =
        ∑ k, ∑ l, ∑ β, c k i l α β * derivCoord i (derivCoord k (derivCoord l u)) x β := by
    rw [coordDerivative (hrow i)]
    change fderiv ℝ (fun y => ∑ k, ∑ l, ∑ β, F i k l α β y) x (basis i) = _
    rw [fderiv_fun_sum (fun k _ => DifferentiableAt.fun_sum fun l _ =>
      DifferentiableAt.fun_sum fun β _ => hF i k l α β)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_fun_sum (fun l _ => DifferentiableAt.fun_sum fun β _ => hF i k l α β)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_fun_sum (fun β _ => hF i k l α β)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    unfold F
    have hdβ : DifferentiableAt ℝ (fun y => derivCoord k (derivCoord l u) y β) x :=
      (scalarEval β).differentiableAt.comp x (hdiff k l)
    rw [fderiv_const_mul hdβ,
      smul_apply, smul_eq_mul, ← coordDerivative (hdiff k l)]
  apply PiLp.ext
  intro α
  change (-(∑ i, derivCoord i (fluxRow G i) x)).ofLp α =
    -(∑ k, ∑ i, ∑ l, ∑ β, c k i l α β * derivCoord k (derivCoord i (derivCoord l u)) x β)
  simp only [WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, hder]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [derivSwap ((derivCoordOn hU hu l).contDiffAt (hU.mem_nhds hx)) i k]

private theorem weakGradAdd {Ω : Domain d} {v w : Field d m} {V W : Fin d → Field d m}
    (hv : HasWeakGradient Ω v V) (hw : HasWeakGradient Ω w W) :
    HasWeakGradient Ω (v + w) (V + W) := by
  refine ⟨hv.1.add hw.1, fun i => (hv.2.1 i).add (hw.2.1 i), ?_⟩
  intro i φ hφ hc hsub
  obtain ⟨hv₁, hv₂, ev⟩ := hv.2.2 i φ hφ hc hsub
  obtain ⟨hw₁, hw₂, ew⟩ := hw.2.2 i φ hφ hc hsub
  simp only [Pi.add_apply, inner_add_left]
  refine ⟨hv₁.add hw₁, hv₂.add hw₂, ?_⟩
  rw [integral_add hv₁ hw₁, integral_add hv₂ hw₂, ev, ew, neg_add]

private theorem weakPairAdd (H : Tensor d m) (V W : Fin d → Field d m) (φ : Field d m) :
    weakFluxPairing H (V + W) φ = weakFluxPairing H V φ + weakFluxPairing H W φ := by
  funext x
  simp only [weakFluxPairing, Pi.add_apply, WithLp.ofLp_add, add_mul, mul_add,
    Finset.sum_add_distrib]

private theorem weakPairGrad (H : Tensor d m) (v φ : Field d m) :
    weakFluxPairing H (fluxRow (gradVec v)) φ = gradientPair (fun _ => H) (gradVec v) (gradVec φ) := by
  funext x
  simp only [weakFluxPairing, gradientPair, PiLp.inner_apply, Fintype.sum_prod_type,
    actOnGradient, gradVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  simp only [fluxRow, vec, WithLp.ofLp_toLp, Real.inner_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  rfl

private theorem classicalWeak {Ω : Domain d} (hd : 2 ≤ d) {H : Tensor d m}
    {F g v : Field d m} (hv : ClassicalNeumann Ω (fun _ => H) F g v)
    (hF : MemLp F 2 (bulk Ω)) :
    WeakNeumann Ω H F (fluxPairing Ω g) v := by
  have hlocal := SmoothLocalEnergy.proof Ω Ω.interior Ω.normal hd (referenceClass Ω)
    .conormal v hv.1 (by simp)
  obtain ⟨R, hR, hsub⟩ := Ω.bounded.subset_ball_lt 0 (0 : Point d)
  have hgrad := (hlocal 0 R hR).1
  rw [inter_eq_left.mpr hsub] at hgrad
  refine ⟨hF, hv.2.2.2.1, hv.2.2.2.2, fluxRow (gradVec v),
    (MainWeakGradientBridge.proof Ω v (gradVec v)).mp hgrad, ?_⟩
  intro φ hφ
  obtain ⟨hg, hf, ht, he⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (referenceClass Ω)
    (fun _ => H) v φ (fun _ _ _ _ => ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩)
    hv.1 hφ (Or.inl Ω.bounded)
  have ho : IsOpen Ω.interior := by
    obtain ⟨ρ, hρ, h, _⟩ := Ω.definingFunction
    rw [h]
    exact isOpen_lt hρ.continuous continuous_const
  have ef : (fun x => inner ℝ (ellipticOp (fun _ => H) v x) (φ x)) =ᵐ[bulk Ω]
      (fun x => inner ℝ (F x) (φ x)) :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx => congrArg (fun a => inner ℝ a (φ x)) (hv.2.1 hx)
  have et : (fun x => inner ℝ (conormal (fun _ => H) (Ω.normal x) v x) (φ x)) =ᵐ[surface Ω]
      (fun x => inner ℝ (g x) (φ x)) :=
    (aeBoundary Ω).mono fun x hx => congrArg (fun a => inner ℝ a (φ x)) (hv.2.2.1 x hx)
  rw [weakPairGrad]
  exact ⟨hf.congr ef, hg,
    he.trans (congrArg₂ (· + ·) (integral_congr_ae ef) (integral_congr_ae et))⟩

private theorem meanNormalBound (Ω : Domain d) (A : Coeff d m) (χ : Corrector d m)
    (Φ : FluxPotential d m) (ψ : SecondCorrector d m) :
    ∃ M > 0, ∀ u : Field d m, SmoothNear (closure Ω.interior) u →
      ∀ x ∈ boundary Ω, ‖normalFlux Ω.normal (rateHigherMeanFlux A χ Φ ψ u) x‖ ≤
        M * smoothWInfty Ω 2 u := by
  classical
  let c := thirdOrderCoefficient A χ Φ ψ
  let M := ∑ i, ∑ α : Fin m, ∑ k, ∑ l, ∑ β : Fin m, ‖c k i l α β‖
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M + 1, by positivity, fun u hu x hx => ?_⟩
  let W := smoothWInfty Ω 2 u
  obtain ⟨U, hU, hsub, hs⟩ := hu
  have hjet (k l : Fin d) (β : Fin m) : ‖derivCoord k (derivCoord l u) x β‖ ≤ W :=
    (secondCoord_le u x k l β (hs.contDiffAt (hU.mem_nhds (hsub (frontier_subset_closure hx))))).trans
      (jet_le_WInfty ⟨U, hU, hsub, hs⟩ (frontier_subset_closure hx) le_rfl)
  have hn (i : Fin d) : ‖Ω.normal x i‖ ≤ 1 :=
    (coord_norm_le _ _).trans_eq (normalUnit Ω hx)
  calc
    _ ≤ ∑ i, ‖Ω.normal x i • fluxRow (rateHigherMeanFlux A χ Φ ψ u) i x‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ α : Fin m, ∑ k, ∑ l, ∑ β : Fin m, ‖c k i l α β‖ * W := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      refine ((mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
      refine (normVec _).trans (Finset.sum_le_sum fun α _ => ?_)
      change ‖∑ k, ∑ l, ∑ β, c k i l α β * derivCoord k (derivCoord l u) x β‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hjet k l β) (norm_nonneg _)
    _ = M * W := by simp only [M, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (smoothW_nonneg Ω 2 u)

private theorem tangentBound (Ω : Domain d) {x : Point d} (hx : x ∈ boundary Ω)
    (i j : Fin d) : ‖tangent (Ω.normal x) i j‖ ≤ 2 := by
  have h (k : Fin d) : ‖Ω.normal x k‖ ≤ 1 := (coord_norm_le _ _).trans_eq (normalUnit Ω hx)
  exact (norm_sub_le _ _).trans (by
    simp only [norm_smul, basis_norm, mul_one, ← one_add_one_eq_two]
    exact add_le_add (h i) (h j))

private theorem tangentialNorm (Ω : Domain d) {x : Point d} (hx : x ∈ boundary Ω)
    (D : Point d → Vec (NeumannIndex d m × Fin d)) :
    ‖tangentialConormal Ω D x‖ ≤ (m * (d * (d * (2 * d))) : ℝ) * ‖D x‖ := by
  refine (normVec _).trans ?_
  calc
    _ ≤ ∑ _α : Fin m, ∑ _i : Fin d, ∑ _j : Fin d, 2 * ((d : ℝ) * ‖D x‖) := by
      refine Finset.sum_le_sum fun α _ => ?_
      change ‖∑ i, ∑ j, inner ℝ (row (D x) (i, j, α)) (tangent (Ω.normal x) i j)‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hrow : ‖row (D x) (i, j, α)‖ ≤ (d : ℝ) * ‖D x‖ := by
        refine (normVec _).trans ((Finset.sum_le_sum (g := fun _ => ‖D x‖) fun a _ =>
          coord_norm_le (D x) ((i, j, α), a)).trans_eq ?_)
        simp [nsmul_eq_mul]
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul hrow (tangentBound Ω hx i j) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private theorem continuousRowTangent {ι : Type*} [Fintype ι] (a : ι) (i j : Fin d) :
    Continuous (fun p : Point d × Vec (ι × Fin d) =>
      inner ℝ (row p.2 a) (tangent p.1 i j)) := by
  have hr : ContDiff ℝ ∞ (fun p : Point d × Vec (ι × Fin d) => row p.2 a) := by
    apply contDiff_euclidean.2
    intro k
    exact (scalarEval (a, k)).contDiff.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun n : Point d => tangent n i j) :=
    (((scalarEval i).contDiff.smul (contDiff_const (c := basis j))).sub
      ((scalarEval j).contDiff.smul (contDiff_const (c := basis i))))
  exact hr.continuous.inner (𝕜 := ℝ) (ht.continuous.comp continuous_fst)

private theorem continuousContraction {ι : Type*} [Fintype ι]
    (a : Fin d → Fin d → Fin m → ι) :
    Continuous (fun p : Point d × Vec (ι × Fin d) =>
      vec (fun α : Fin m => ∑ i, ∑ j, inner ℝ (row p.2 (a i j α)) (tangent p.1 i j))) := by
  let f : Point d × Vec (ι × Fin d) → (Fin m → ℝ) :=
    fun p α => ∑ i, ∑ j, inner ℝ (row p.2 (a i j α)) (tangent p.1 i j)
  have hf : Continuous f := by
    apply continuous_pi
    intro α
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuousRowTangent (a i j α) i j
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp hf

private theorem measurableContraction {ι : Type*} [Fintype ι]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : X → Point d} {D : X → Vec (ι × Fin d)}
    (hn : AEStronglyMeasurable n μ) (hD : AEStronglyMeasurable D μ)
    (a : Fin d → Fin d → Fin m → ι) :
    AEStronglyMeasurable (fun x => vec (fun α : Fin m =>
      ∑ i, ∑ j, inner ℝ (row (D x) (a i j α)) (tangent (n x) i j))) μ := by
  let P : X → Point d × Vec (ι × Fin d) := fun x => (n x, D x)
  let Q : Point d × Vec (ι × Fin d) → Value m := fun p =>
    vec (fun α : Fin m => ∑ i, ∑ j, inner ℝ (row p.2 (a i j α)) (tangent p.1 i j))
  have hp : AEStronglyMeasurable P μ := hn.prodMk hD
  have hq : Continuous Q := continuousContraction a
  have hqp : AEStronglyMeasurable (fun x => Q (P x)) μ :=
    Continuous.comp_aestronglyMeasurable (g := Q) (f := P) hq hp
  exact hqp

private theorem measurableTangential {Ω : Domain d}
    {D : Point d → Vec (NeumannIndex d m × Fin d)}
    (hD : Integrable D (surface Ω)) :
    AEStronglyMeasurable (tangentialConormal Ω D) (surface Ω) := by
  have hn : AEStronglyMeasurable Ω.normal (surface Ω) :=
    (smoothOnBoundary Ω.smoothNormal).aestronglyMeasurable isClosed_frontier.measurableSet
  apply measurableContraction (ι := NeumannIndex d m) (D := D) hn hD.aestronglyMeasurable
    (fun i j α => (i, j, α))

private theorem normalMeanContinuous {Ω : Domain d} {A : Coeff d m} {χ : Corrector d m}
    {Φ : FluxPotential d m} {ψ : SecondCorrector d m} {u : Field d m}
    (hu : SmoothNear (closure Ω.interior) u) :
    ContinuousOn (normalFlux Ω.normal (rateHigherMeanFlux A χ Φ ψ u)) (boundary Ω) := by
  obtain ⟨U, hU, hsub, hu⟩ := hu
  have hn := smoothOnBoundary Ω.smoothNormal
  apply continuousOn_finsetSum
  intro i _
  have hi : ContinuousOn (fun x => Ω.normal x i) (boundary Ω) :=
    (scalarEval i).continuous.comp_continuousOn hn
  have hr : ContinuousOn (fluxRow (rateHigherMeanFlux A χ Φ ψ u) i) (boundary Ω) := by
    have hrow : ContDiffOn ℝ ∞ (fluxRow (rateHigherMeanFlux A χ Φ ψ u) i) U :=
      contDiffOn_euclidean.2 fun α => contDiffOn_euclidean.1
        (meanFluxOn (A := A) (χ := χ) (Φ := Φ) (ψ := ψ) hU hu) (i, α)
    exact hrow.continuousOn.mono (frontier_subset_closure.trans hsub)
  exact hi.smul hr

public theorem boundOfDomination {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Point d)} {p : ℝ} {f : Point d → E} {g : Point d → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g (exponent p) μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
    LpBound p μ f (normLp p μ g) :=
  ⟨hg.mono' hf h, ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf h)⟩

private theorem sumDomination {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {μ : Measure (Point d)} [IsFiniteMeasure μ]
    {f : Point d → E} {D : Point d → F} {M L W : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hf : AEStronglyMeasurable f μ) (hD : Integrable D μ)
    (hDom : ∀ᵐ x ∂μ, ‖f x‖ ≤ M * W + L * ‖D x‖) :
    Integrable f μ ∧ ∀ q > 1, MemLp D (exponent q) μ →
      LpBound q μ f ((1 + L + M * normLp q μ (fun _ => (1 : ℝ))) *
        (normLp q μ D + W)) := by
  let g : Point d → ℝ := (fun _ => M * W) + L • (fun x => ‖D x‖)
  have hg {p : ℝ} (hp : MemLp D (exponent p) μ) :
      MemLp g (exponent p) μ := by
    have h₁ : MemLp (fun _ : Point d => M * W) (exponent p) μ := memLp_const _
    have h₂ : MemLp (fun x => ‖D x‖) (exponent p) μ := hp.norm
    exact h₁.add (h₂.const_smul L)
  refine ⟨?_, fun q hq hqD => ?_⟩
  · have hD' : MemLp D (exponent 1) μ := by simpa [exponent] using memLp_one_iff_integrable.mpr hD
    have hg' := (boundOfDomination hf (hg hD') hDom).1
    exact (memLp_one_iff_integrable.mp (by simpa [exponent] using hg'))
  · have hfg := boundOfDomination hf (hg hqD) hDom
    refine ⟨hfg.1, hfg.2.trans ?_⟩
    have hp : 1 ≤ exponent q := by simpa [exponent] using ENNReal.ofReal_le_ofReal hq.le
    have htri : normLp q μ g ≤
        (M * W) * normLp q μ (fun _ => (1 : ℝ)) + L * normLp q μ D := by
      have h := lpNorm_add_le (g := L • (fun x => ‖D x‖)) (memLp_const (μ := μ) (M * W)) hp
      change lpNorm g (exponent q) μ ≤ _
      refine h.trans_eq ?_
      rw [show (fun _ : Point d => M * W) = (M * W) • (fun _ => (1 : ℝ)) from
        funext fun x => by simp, lpNorm_const_smul, lpNorm_const_smul, lpNorm_norm hqD.aestronglyMeasurable]
      simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM hW), abs_of_nonneg hL, normLp]
    refine htri.trans ?_
    have hN : 0 ≤ normLp q μ D := lpNorm_nonneg
    have hA : 0 ≤ normLp q μ (fun _ => (1 : ℝ)) := lpNorm_nonneg
    nlinarith [mul_nonneg hM hA, mul_nonneg (mul_nonneg hM hA) hN, mul_nonneg hL hW]

private theorem gstarBounds {Ω : Domain d} (hd : 2 ≤ d)
    {G : FluxField d m} {M W : ℝ} (hM : 0 < M) (hW : 0 ≤ W)
    (hc : ContinuousOn (normalFlux Ω.normal G) (boundary Ω))
    (hb : ∀ x ∈ boundary Ω, ‖normalFlux Ω.normal G x‖ ≤ M * W)
    {D : Point d → Vec (NeumannIndex d m × Fin d)} (hD : Integrable D (surface Ω)) :
    let g := rateHigherGstar Ω G D
    let L := (m * (d * (d * (2 * d))) : ℝ)
    Integrable g (surface Ω) ∧ ∀ q > 1, MemLp D (exponent q) (surface Ω) →
      LpBound q (surface Ω) g
        ((1 + L + M * normLp q (surface Ω) (fun _ => (1 : ℝ))) *
          (normLp q (surface Ω) D + W)) := by
  intro g L
  let := finiteSurface Ω hd
  have hL : 0 ≤ L := by unfold L; positivity
  have hn := (surfaceTop hc).aestronglyMeasurable
  have hg : AEStronglyMeasurable g (surface Ω) :=
    hn.add (measurableTangential hD)
  have hDom : ∀ᵐ x ∂surface Ω, ‖g x‖ ≤ M * W + L * ‖D x‖ :=
    (aeBoundary Ω).mono fun x hx =>
      (norm_add_le _ _).trans (add_le_add (hb x hx) (tangentialNorm Ω hx D))
  exact sumDomination hM.le hL hW hg hD hDom

/-- Effective bulk and surface equations for the sum of the two normalized parts.
SZ16 L3495–3506 and L3744–3763. -/
public theorem higherLimit : RateHigherLimit.Stmt := by
  intro d m Ω A H χ Φ ψ hd _hψ _hint
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨M, hM, hbound⟩ := meanNormalBound Ω A χ Φ ψ
  let L := (m * (d * (d * (2 * d))) : ℝ)
  let C (q : ℝ) := 1 + L + M * normLp q (surface Ω) (fun _ => (1 : ℝ))
  refine ⟨C, fun q _ => ?_, ?_⟩
  · have hA : 0 ≤ normLp q (surface Ω) (fun _ => (1 : ℝ)) := lpNorm_nonneg
    dsimp [C, L]
    positivity
  intro u v₁ v₂ gbar D hu hD hv₁ G hv₂ gstar
  have hcG : ContinuousOn (normalFlux Ω.normal G) (boundary Ω) :=
    normalMeanContinuous (A := A) (χ := χ) (Φ := Φ) (ψ := ψ) hu
  have hgf := gstarBounds hd₂ hM (smoothW_nonneg Ω 2 u) hcG (hbound u hu) hD.2.1
  refine ⟨hgf.1, fun q hq => hgf.2 q hq.1, ?_⟩
  obtain ⟨U, hU, hsub, hs⟩ := hu
  let F := higherSource (thirdOrderCoefficient A χ Φ ψ) u
  have hsource : EqOn (-fluxDiv G) F Ω.interior :=
    (meanSource (A := A) (χ := χ) (Φ := Φ) (ψ := ψ) hU hs).mono (subset_closure.trans hsub)
  let := finiteBulk Ω
  have hF : MemLp F 2 (bulk Ω) :=
    (smoothBulkTop (Ω := Ω) ((higherSourceOn (c := thirdOrderCoefficient A χ Φ ψ) hU hs).continuousOn.mono hsub)).mono_exponent le_top
  have hv₂' : ClassicalNeumann Ω (fun _ => H) F (normalFlux Ω.normal G) v₂ :=
    ⟨hv₂.1, fun x hx => (hv₂.2.1 hx).trans (hsource hx), hv₂.2.2⟩
  obtain ⟨_, hi₁, hz₁, V, hV, he₁⟩ := hv₁
  obtain ⟨_, hi₂, hz₂, W, hW, he₂⟩ := classicalWeak hd₂ hv₂' hF
  refine ⟨hF, hi₁.add hi₂, by simp only [Pi.add_apply, integral_add hi₁ hi₂, hz₁, hz₂, add_zero],
    V + W, weakGradAdd hV hW, ?_⟩
  intro φ hφ
  obtain ⟨_, hVφ, e₁⟩ := he₁ φ hφ
  obtain ⟨hFφ, hWφ, e₂⟩ := he₂ φ hφ
  obtain ⟨hTφ, eT⟩ := tangentialPair hd₂ hD hφ
  let := finiteSurface Ω hd₂
  have hNφ : Integrable (fun x => inner ℝ (normalFlux Ω.normal G x) (φ x)) (surface Ω) := by
    obtain ⟨T, _, hT, hφT⟩ := hφ
    have hc : ContinuousOn (fun x => inner ℝ (normalFlux Ω.normal G x) (φ x)) (boundary Ω) :=
      (normalMeanContinuous (A := A) (χ := χ) (Φ := Φ) (ψ := ψ) ⟨U, hU, hsub, hs⟩).inner (𝕜 := ℝ)
        (hφT.continuousOn.mono (frontier_subset_closure.trans hT))
    exact (surfaceTop hc).integrable (by simp)
  refine ⟨hFφ, by rw [weakPairAdd]; exact hVφ.add hWφ, ?_⟩
  rw [weakPairAdd]
  simp only [Pi.add_apply]
  rw [integral_add hVφ hWφ, e₁, e₂, ← eT]
  have eG : fluxPairing Ω gstar φ =
      fluxPairing Ω (normalFlux Ω.normal G) φ + fluxPairing Ω (tangentialConormal Ω D) φ := by
    unfold fluxPairing
    change (∫ x, inner ℝ (normalFlux Ω.normal G x + tangentialConormal Ω D x) (φ x) ∂surface Ω) = _
    simp only [inner_add_left]
    exact integral_add hNφ hTφ
  rw [eG]
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, zero_add]
  abel

end HigherRateAux

public theorem RateHigherLimit.proof : RateHigherLimit.Stmt :=
  HigherRateAux.higherLimit

end BoundaryLayers
