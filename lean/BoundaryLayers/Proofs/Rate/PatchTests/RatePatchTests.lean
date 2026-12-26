/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.PatchTests
public import BoundaryLayers.Statements.Found.Estimates
public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Found.MultiplicativeTraces.Main
import BoundaryLayers.Proofs.Found.StripBoundsAndReflection.Main
import BoundaryLayers.Proofs.Rate.PatchGeometry.RatePatchCompare
import BoundaryLayers.Proofs.Rate.PatchTests.Footprints
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import BoundaryLayers.Proofs.Found.BulkIntegrationByParts.Main
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Homogenized adjoint test weights for PROOF §6.4.
The patch jet bound replaces the kernel estimate in AKMP L1611–1626.
The two Neumann weights arise from SZ16 L2335–2359. -/

open MeasureTheory Set Metric Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
open RatePatchFootprints

private theorem patchCapNonempty (Ω : Domain d) {p : Point d}
    (hp : p ∈ boundary Ω) {r : ℝ} (hr : 0 < r) :
    (Ω.interior ∩ ball p r).Nonempty := by
  obtain ⟨x, hx, hxp⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hp) r hr
  exact ⟨x, hx, mem_ball.mpr (by simpa [dist_comm] using hxp)⟩

private theorem patchSmoothConst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Set (Point d)) (c : V) : SmoothNear s (fun _ => c) :=
  ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

private theorem patchSmoothMono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s t : Set (Point d)} {v : Point d → V} (h : SmoothNear t v) (hst : s ⊆ t) :
    SmoothNear s v := by
  obtain ⟨U, hU, htU, hv⟩ := h
  exact ⟨U, hU, hst.trans htU, hv⟩

private theorem patchSmoothSub {s : Set (Point d)} {v : Field d m}
    (h : SmoothNear s v) (c : Value m) : SmoothNear s (fun x => v x - c) := by
  obtain ⟨U, hU, htU, hv⟩ := h
  exact ⟨U, hU, htU, hv.sub contDiffOn_const⟩

private theorem patchSmoothFDeriv {s : Set (Point d)} {v : Field d m}
    (h : SmoothNear s v) : SmoothNear s (fderiv ℝ v) := by
  obtain ⟨U, hU, htU, hv⟩ := h
  exact ⟨U, hU, htU, hv.fderiv_of_isOpen hU (by simp)⟩

private theorem patchContDiffAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set (Point d)} {v : Point d → V} (h : SmoothNear s v) {x : Point d} (hx : x ∈ s) :
    ContDiffAt ℝ ∞ v x := by
  obtain ⟨U, hU, htU, hv⟩ := h
  exact hv.contDiffAt (hU.mem_nhds (htU hx))

private def patchPack (d m : ℕ) :
    (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) :=
  (EuclideanSpace.equiv (ι := Fin d × Fin m) (𝕜 := ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun (i, α) => (EuclideanSpace.proj (𝕜 := ℝ) α).comp
      (ContinuousLinearMap.apply ℝ (Value m) (basis i)))

private theorem patchSmoothGrad {s : Set (Point d)} {v : Field d m}
    (h : SmoothNear s v) : SmoothNear s (gradVec v) := by
  obtain ⟨U, hU, htU, hv⟩ := patchSmoothFDeriv h
  exact ⟨U, hU, htU, (patchPack d m).contDiff.comp_contDiffOn hv⟩

private theorem patchConstantJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Set (Point d)) (r : ℝ) (j : ℕ) (c : V) {M : ℝ} (hM : ‖c‖ ≤ M) :
    ScaledDerivBound j r s M (fun _ => c) := by
  intro i _ x _
  cases i with
  | zero => simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hM
  | succ i => simpa [iteratedFDeriv_succ_const] using (norm_nonneg c).trans hM

private theorem patchCoefficientBound (H : Tensor d m) :
    ∃ M ≥ 0, ∀ j r s, ScaledCoeffBound j r s M (fun _ => H) := by
  classical
  let S := (Finset.univ : Finset (Fin d × Fin d × Fin m × Fin m))
  let f (i : Fin d × Fin d × Fin m × Fin m) : ℝ := ‖H i.1 i.2.1 i.2.2.1 i.2.2.2‖
  refine ⟨∑ x ∈ S, f x, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro j r s i k α β
  apply patchConstantJet s r j (H i k α β)
  change f (i, k, α, β) ≤ _
  exact Finset.single_le_sum (f := f) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, k, α, β))

private theorem patchBoundaryPoint (Ω : Domain d) (hd : 2 ≤ d) : (boundary Ω).Nonempty := by
  have hnt : Nontrivial (Point d) := by
    let i : Fin d := ⟨0, by omega⟩
    exact ⟨⟨basis i, 0, by
      intro h
      have h' := congrArg (fun v : Point d => v i) h
      simp [basis] at h'⟩⟩
  apply (DomainClassBasic.proof Ω _ _ hd (patchReference Ω)).2.2.2.1
  intro he
  exact NormedSpace.unbounded_univ ℝ (Point d) (he ▸ Ω.bounded)

private theorem patchPoincare (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ P > 0, ∀ (bc : BoundaryCondition) (A : Coeff d m) (F u : Field d m),
      BdryTestSolution Ω bc A F u → MemLp (gradVec u) 2 (bulk Ω) ∧
        normLp 2 (bulk Ω) u ≤ P * normLp 2 (bulk Ω) (gradVec u) := by
  obtain ⟨p, hp⟩ := patchBoundaryPoint Ω hd
  obtain ⟨r₀, hr₀⟩ := Ω.bounded.subset_ball p
  let r := max r₀ 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hsub : Ω.interior ⊆ ball p r := hr₀.trans (ball_subset_ball (le_max_left _ _))
  have hcap : Ω.interior ∩ ball p r = Ω.interior := inter_eq_left.mpr hsub
  have hdiam x (hx : x ∈ Ω.interior) y (hy : y ∈ Ω.interior) : dist x y ≤ 2 * r := by
    have hx' := mem_ball.mp (hsub hx)
    have hy' := mem_ball.mp (hsub hy)
    have ht := dist_triangle x p y
    rw [dist_comm p y] at ht
    linarith
  obtain ⟨D, hD, hdir⟩ := CapZeroPoincare.proof (d := d) hd
  obtain ⟨N, hN, hneu⟩ := ConvexMeanPoincare.proof (d := d) hd
  refine ⟨D * r + N * (2 * r), by positivity, ?_⟩
  intro bc A F u hu
  cases bc with
  | dirichlet =>
    have h := hdir Ω Ω.interior Ω.normal (patchReference Ω) p hp r hr u
      (by rw [hcap]; exact hu.1) (fun _ hx => hu.2.2.1 hx.1)
    rw [hcap] at h
    exact ⟨h.1, h.2.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) lpNorm_nonneg)⟩
  | conormal =>
    have h := hneu Ω.interior (2 * r) (patchOpen Ω) Ω.nonempty Ω.convex
      (by positivity) hdiam u hu.1
    have hzero : volumeMean Ω.interior u = 0 := by
      unfold volumeMean
      change _ • (∫ x, u x ∂bulk Ω) = _
      rw [(hu.2.2.2 rfl).2, smul_zero]
    rw [hzero] at h
    simp only [sub_zero] at h
    exact ⟨h.2.1, h.2.2.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) lpNorm_nonneg)⟩

private theorem patchInteriorMemLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Domain d} {v : Point d → V} (hv : SmoothNear (closure Ω.interior) v) :
    MemLp v 2 (bulk Ω) := by
  obtain ⟨U, _, hU, h⟩ := hv
  have hK := Ω.bounded.isCompact_closure
  have hvK := h.continuousOn.mono hU
  let : IsFiniteMeasure (volume.restrict (closure Ω.interior)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hvK
  exact (MemLp.of_bound (p := 2) (hvK.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono hC)).mono_measure
      (Measure.restrict_mono_set volume subset_closure)

private theorem patchInnerBound {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure X} {v w : X → V} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ x, inner ℝ (v x) (w x) ∂μ) ≤ normLp 2 μ v * normLp 2 μ w := by
  have h := real_inner_le_norm (hv.toLp v) (hw.toLp w)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at h
  rw [normLp, normLp, patchExponent, ← toReal_eLpNorm, ← toReal_eLpNorm]
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem patchCoercivity {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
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

/-- Green's identity and the normalized energy bound, SLN L629–636. -/

private theorem patchEnergy (Ω : Domain d) (H : Tensor d m) {ell : ℝ}
    (hd : 2 ≤ d) (hH : Elliptic ell (fun _ => H)) :
    ∃ E > 0, ∀ (bc : BoundaryCondition) (f u : Field d m),
      MemLp f 2 (bulk Ω) → BdryTestSolution Ω bc (fun _ => H) f u →
      MemLp (gradVec u) 2 (bulk Ω) ∧
        normLp 2 (bulk Ω) (gradVec u) ≤ E * normLp 2 (bulk Ω) f ∧
        normLp 2 (bulk Ω) u ≤ E * normLp 2 (bulk Ω) f := by
  obtain ⟨P, hP, hp⟩ := patchPoincare (m := m) Ω hd
  have hPE : 0 < P / ell := div_pos hP hH.1
  refine ⟨P / ell + P * (P / ell), by positivity, ?_⟩
  intro bc f u hf hu
  obtain ⟨hgrad, hPu⟩ := hp bc _ _ _ hu
  obtain ⟨hi, _, _, he⟩ := DomainGreen.proof Ω Ω.interior Ω.normal hd (patchReference Ω)
    (fun _ => H) u u (fun i j α β => patchSmoothConst _ (H i j α β)) hu.1 hu.1 (Or.inl Ω.bounded)
  have hb : (∫ x, inner ℝ (conormal (fun _ => H) (Ω.normal x) u x) (u x)
      ∂domainSurface Ω.interior) = 0 := by
    rw [← integral_zero (α := Point d) (G := ℝ) (μ := domainSurface Ω.interior)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    cases bc with
    | dirichlet => rw [hu.2.2.1 hx]; simp
    | conormal => rw [hu.2.2.1 x hx]; simp
  have hf' : (∫ x in Ω.interior, inner ℝ (ellipticOp (fun _ => H) u x) (u x)) =
      ∫ x, inner ℝ (f x) (u x) ∂bulk Ω := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (patchOpen Ω).measurableSet] with x hx
    rw [hu.2.1 hx]
  have hc := integral_mono (((memLp_two_iff_integrable_sq_norm
    hgrad.aestronglyMeasurable).mp hgrad).const_mul ell) hi
      (fun x => patchCoercivity hH (gradVec u) x)
  rw [integral_const_mul, ← patchNormSq hgrad] at hc
  change ell * normLp 2 (bulk Ω) (gradVec u) ^ 2 ≤
    ∫ x in Ω.interior, gradientPair (fun _ => H) (gradVec u) (gradVec u) x at hc
  rw [he, hb, add_zero, hf'] at hc
  have h := hc.trans ((patchInnerBound hf (patchInteriorMemLp hu.1)).trans
    (mul_le_mul_of_nonneg_left hPu lpNorm_nonneg))
  let g := normLp 2 (bulk Ω) (gradVec u)
  let a := normLp 2 (bulk Ω) f
  have ha : 0 ≤ a := lpNorm_nonneg
  have hg : g ≤ P / ell * a := by
    by_cases hz : g = 0
    · rw [hz]; positivity
    have hgpos : 0 < g := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hz)
    rw [div_mul_eq_mul_div, le_div_iff₀ hH.1]
    apply (mul_le_mul_iff_right₀ hgpos).mp
    have hh : ell * g ^ 2 ≤ a * (P * g) := h
    nlinarith only [hh]
  refine ⟨hgrad, hg.trans ?_, hPu.trans ((mul_le_mul_of_nonneg_left hg hP.le).trans ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hPE.le) ha

private theorem patchNormLe {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedAddCommGroup W] {μ : Measure X}
    {v : X → V} {w : X → W} (hw : MemLp w 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hv : AEStronglyMeasurable v μ) (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ C * ‖w x‖) :
    normLp 2 μ v ≤ C * normLp 2 μ w := by
  simp only [normLp, patchExponent]
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have h' : eLpNorm v 2 μ ≤ eLpNorm (C • fun x => ‖w x‖) 2 μ := by
    exact eLpNorm_mono_ae_real hv h
  have hfin := (hw.norm.const_mul C).eLpNorm_lt_top.ne
  refine (ENNReal.toReal_mono hfin h').trans_eq ?_
  rw [toReal_eLpNorm, toReal_eLpNorm]
  change lpNorm (C • (fun x => ‖w x‖)) 2 μ = _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hC, lpNorm_norm hw.aestronglyMeasurable]

private theorem patchPackInjective : Function.Injective (patchPack d m) := by
  intro L M h
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro i
  ext α
  have he := congrArg (fun w : Vec (Fin d × Fin m) => w (i, α)) h
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact he

private theorem patchZeroNormalFlux (Ω : Domain d) :
    normalFlux Ω.normal (0 : FluxField d m) = 0 := by
  funext x
  have hz (i : Fin d) : fluxRow (0 : FluxField d m) i x = 0 := by ext α; rfl
  simp [normalFlux, hz]

private theorem patchHessianZero {Ω : Domain d} {A : ℝ} {f u : Field d m}
    (h : LpBound 2 (bulk Ω) (hessian u)
      (A * (normLp 2 (bulk Ω) f + normLp 2 (bulk Ω) (fderiv ℝ (0 : FluxField d m)) +
        (1 : ℝ)⁻¹ * (normLp 2 (bulk Ω) (0 : FluxField d m) +
          normLp 2 (bulk Ω) (gradVec u))))) :
    LpBound 2 (bulk Ω) (hessian u) (A * (normLp 2 (bulk Ω) f + normLp 2 (bulk Ω) (gradVec u))) := by
  have he : fderiv ℝ (0 : FluxField d m) = 0 := funext fun _ => fderiv_const_apply _
  have h' := h.2
  simp only [he, normLp, lpNorm_zero, add_zero, inv_one, zero_add, one_mul] at h'
  exact ⟨h.1, h'⟩

private theorem patchMemLpEqZero {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (μ : Measure X) (v : X → V) (h : ∀ x, v x = 0) : MemLp v 2 μ :=
  (memLp_congr_ae (p := 2) (ae_of_all μ fun x => (h x).symm)).mp MemLp.zero'

private theorem patchHessian (h2 : GlobalSmoothH2.Stmt) (Ω : Domain d)
    (H : Tensor d m) {ell : ℝ} (hd : 2 ≤ d) (hH : Elliptic ell (fun _ => H)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (bc : BoundaryCondition) (f u : Field d m),
      SmoothNear (closure Ω.interior) f → BdryTestSolution Ω bc (fun _ => H) f u →
      MemLp (gradVec u) 2 (bulk Ω) →
      LpBound 2 (bulk Ω) (hessian u) (A * (normLp 2 (bulk Ω) f + normLp 2 (bulk Ω) (gradVec u))) := by
  obtain ⟨M, hM, hcoeff⟩ := patchCoefficientBound H
  obtain ⟨A, hA, hH2⟩ := h2 (m := m) Ω ell M hd hH.1 hM
  refine ⟨A, Nat.cast_pos.mpr hA, ?_⟩
  intro bc f u hf hu hm
  let G : FluxField d m := 0
  have hbc : HasBoundaryCondition bc (boundary Ω) Ω.normal (fun _ => H) u
      (match (generalizing := false) bc with | .dirichlet => 0 | .conormal => normalFlux Ω.normal G) := by
    rw [show normalFlux Ω.normal G = 0 from patchZeroNormalFlux Ω]
    cases bc <;> exact hu.2.2.1
  have hGm : MemLp G 2 (bulk Ω) := MemLp.zero
  have hDGm : MemLp (fderiv ℝ G) 2 (bulk Ω) :=
    patchMemLpEqZero (bulk Ω) (fderiv ℝ G)
      (fun x => fderiv_const_apply (x := x) (0 : Vec (Fin d × Fin m)))
  have hsA : SmoothCoeffNear (closure Ω.interior) (fun _ => H) :=
    fun i j α β => patchSmoothConst _ (H i j α β)
  have hSG : SmoothNear (closure Ω.interior) G := patchSmoothConst _ (0 : Vec (Fin d × Fin m))
  apply patchHessianZero (f := f)
  exact hH2 Ω.interior Ω.normal (patchReference Ω) bc 1 (fun _ => H) f u G
    one_pos le_rfl hH hsA (hcoeff 1 1 (closure Ω.interior)) hu.1 hf hSG hu.2.1 hbc
    (patchInteriorMemLp hf) hGm hDGm hm

private theorem patchGlobal (h2 : GlobalSmoothH2.Stmt) (Ω : Domain d)
    (H : Tensor d m) {ell : ℝ} (hd : 2 ≤ d) (hH : Elliptic ell (fun _ => H)) :
    ∃ K > 0, ∀ (bc : BoundaryCondition) (f u : Field d m),
      SmoothNear (closure Ω.interior) f → BdryTestSolution Ω bc (fun _ => H) f u →
      let a := K * normLp 2 (bulk Ω) f
      normLp 2 (bulk Ω) u ≤ a ∧ normLp 2 (bulk Ω) (gradVec u) ≤ a ∧
        normLp 2 (bulk Ω) (fderiv ℝ u) ≤ a ∧
        normLp 2 (bulk Ω) (fderiv ℝ (gradVec u)) ≤ a := by
  obtain ⟨E, hE, henergy⟩ := patchEnergy Ω H hd hH
  obtain ⟨A, hA, hhess⟩ := patchHessian h2 Ω H hd hH
  let L := (patchPack d m).toLinearMap.leftInverse.toContinuousLinearMap
  let K := E + ‖L‖ * E + ‖patchPack d m‖ * (A * (1 + E))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro bc f u hf hu
  obtain ⟨hm, hg, hU⟩ := henergy bc f u (patchInteriorMemLp hf) hu
  have hh := hhess bc f u hf hu hm
  have hΔ : normLp 2 (bulk Ω) (hessian u) ≤
      A * (1 + E) * normLp 2 (bulk Ω) f := by
    apply hh.2.trans
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) hA.le
  have hDu : normLp 2 (bulk Ω) (fderiv ℝ u) ≤ ‖L‖ * normLp 2 (bulk Ω) (gradVec u) := by
    apply patchNormLe hm (norm_nonneg L)
      (patchInteriorMemLp (patchSmoothFDeriv hu.1)).aestronglyMeasurable
    apply ae_of_all
    intro x
    have he : L (gradVec u x) = fderiv ℝ u x :=
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr patchPackInjective) _
    exact he ▸ L.le_opNorm (gradVec u x)
  have hDG : normLp 2 (bulk Ω) (fderiv ℝ (gradVec u)) ≤
      ‖patchPack d m‖ * normLp 2 (bulk Ω) (hessian u) := by
    have hmeas : AEStronglyMeasurable (fderiv ℝ (gradVec u)) (bulk Ω) := by
      obtain ⟨U, hU, hsub, hs⟩ := patchSmoothGrad hu.1
      exact ((hs.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) hU (by simp)).continuousOn.mono
        (subset_closure.trans hsub)).aestronglyMeasurable (patchOpen Ω).measurableSet
    have hhm : MemLp (hessian u) 2 (bulk Ω) := by
      have hhm := hh.1
      rwa [patchExponent] at hhm
    apply patchNormLe hhm (norm_nonneg (patchPack d m)) hmeas
    filter_upwards [ae_restrict_mem (patchOpen Ω).measurableSet] with x hx
    change ‖fderiv ℝ ((patchPack d m) ∘ fderiv ℝ u) x‖ ≤ _
    have hp := (patchContDiffAt (patchSmoothFDeriv hu.1) (subset_closure hx)).differentiableAt (by simp)
    rw [fderiv_comp x (patchPack d m).differentiableAt hp, (patchPack d m).fderiv]
    refine ((patchPack d m).opNorm_comp_le _).trans_eq ?_
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rfl
  have hf₀ : 0 ≤ normLp 2 (bulk Ω) f := lpNorm_nonneg
  have hK₁ : E ≤ K := le_trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg L) hE.le))
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg (patchPack d m)) (by positivity)))
  have hK₂ : ‖L‖ * E ≤ K := by
    dsimp [K]
    linarith [mul_nonneg (norm_nonneg (patchPack d m)) (show 0 ≤ A * (1 + E) by positivity)]
  have hK₃ : ‖patchPack d m‖ * (A * (1 + E)) ≤ K := by
    dsimp [K]
    linarith [mul_nonneg (norm_nonneg L) hE.le]
  refine ⟨hU.trans (mul_le_mul_of_nonneg_right hK₁ hf₀),
    hg.trans (mul_le_mul_of_nonneg_right hK₁ hf₀), ?_, ?_⟩
  · exact hDu.trans ((mul_le_mul_of_nonneg_left hg (norm_nonneg L)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hK₂ hf₀))
  · exact hDG.trans ((mul_le_mul_of_nonneg_left hΔ (norm_nonneg (patchPack d m))).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK₃ hf₀))

private theorem patchMeanBound {μ : Measure (Point d)} [IsFiniteMeasure μ]
    {u : Field d m} (hu : MemLp u 2 μ) :
    ‖(μ.real univ)⁻¹ • (∫ x, u x ∂μ)‖ ≤
      ((μ.real univ)⁻¹ * normLp 2 μ (fun _ => (1 : ℝ))) * normLp 2 μ u := by
  have h := patchInnerBound hu.norm (memLp_const (μ := μ) (p := 2) (1 : ℝ))
  simp only [Real.inner_apply, mul_one] at h
  rw [normLp, lpNorm_norm hu.aestronglyMeasurable] at h
  change (∫ x, ‖u x‖ ∂μ) ≤ normLp 2 μ u * _ at h
  have hμ : 0 ≤ (μ.real univ)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, mul_assoc, mul_comm
    (normLp 2 μ (fun _ => (1 : ℝ)))]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans h) hμ

private theorem patchConstNorm (μ : Measure (Point d)) (c : Value m) :
    normLp 2 μ (fun _ => c) = ‖c‖ * normLp 2 μ (fun _ => (1 : ℝ)) := by
  simp [normLp, patchExponent, lpNorm_const' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))]

private def patchForce (Ω : Domain d) (bc : BoundaryCondition) (F : Field d m) : Value m :=
  match bc with
  | .dirichlet => 0
  | .conormal => -volumeMean Ω.interior F

private def patchValue (Ω : Domain d) (bc : BoundaryCondition) (u : Field d m) : Field d m :=
  match bc with
  | .dirichlet => 0
  | .conormal => centerSurface Ω u

private theorem patchSource (Ω : Domain d) :
    ∃ K > 0, ∀ (bc : BoundaryCondition) (F : Field d m), ContDiff ℝ ∞ F →
      MemLp F 2 (bulk Ω) ∧ SmoothNear (closure Ω.interior) (rateAdjointSource Ω bc F) ∧
      normLp 2 (bulk Ω) (rateAdjointSource Ω bc F) ≤ K * normLp 2 (bulk Ω) F ∧
      ‖patchForce Ω bc F‖ ≤ K * normLp 2 (bulk Ω) F := by
  let μ := bulk Ω
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict Ω.interior from rfl, Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt Ω.bounded.isCompact_closure.measure_lt_top⟩
  let L := normLp 2 μ (fun _ => (1 : ℝ))
  let M := (μ.real univ)⁻¹ * L
  have hL : 0 ≤ L := lpNorm_nonneg
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) lpNorm_nonneg
  refine ⟨1 + M * L + M, by positivity, ?_⟩
  intro bc F hF
  have hs : SmoothNear (closure Ω.interior) F :=
    ⟨univ, isOpen_univ, subset_univ _, hF.contDiffOn⟩
  have hm := patchInteriorMemLp hs
  have hb : ‖volumeMean Ω.interior F‖ ≤ M * normLp 2 μ F := by
    simpa only [volumeMean, M, L, μ, Measure.real, bulk, Measure.restrict_apply_univ]
      using patchMeanBound hm
  cases bc with
  | dirichlet =>
    refine ⟨hm, hs, ?_, ?_⟩
    · change normLp 2 μ F ≤ _
      exact le_mul_of_one_le_left lpNorm_nonneg (by linarith [mul_nonneg hM (show 0 ≤ L from lpNorm_nonneg)])
    · change ‖(0 : Value m)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg (by positivity) lpNorm_nonneg
  | conormal =>
    refine ⟨hm, patchSmoothSub hs _, ?_, ?_⟩
    · have h := lpNorm_sub_le (g := fun _ => volumeMean Ω.interior F) hm (by norm_num)
      have h' : normLp 2 μ (rateAdjointSource Ω .conormal F) ≤
          normLp 2 μ F + normLp 2 μ (fun _ => volumeMean Ω.interior F) := by
        change normLp 2 μ (fun x => F x - volumeMean Ω.interior F) ≤ _
        rw [show (F - fun _ => volumeMean Ω.interior F) = (fun x => F x - volumeMean Ω.interior F)
          from funext fun _ => Pi.sub_apply ..] at h
        simpa only [normLp, patchExponent, μ] using h
      refine h'.trans ?_
      rw [patchConstNorm]
      change normLp 2 μ F + ‖volumeMean Ω.interior F‖ * L ≤ _
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hL)).trans ?_
      nlinarith [mul_nonneg hM (show 0 ≤ normLp 2 μ F from lpNorm_nonneg)]
    · simp only [patchForce, norm_neg]
      exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) lpNorm_nonneg)

private theorem patchPair {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : Set (Point d)} {v : Point d → V}
    {w : Point d → W} (hv : SmoothNear Q v) (hw : SmoothNear Q w) {N : ℕ} {r C D : ℝ}
    (hr : 0 ≤ r) (hC : ScaledDerivBound N r Q C v) (hD : ScaledDerivBound N r Q D w) :
    SmoothNear Q (fun x => (v x, w x)) ∧
      ScaledDerivBound N r Q (max C D) (fun x => (v x, w x)) := by
  constructor
  · obtain ⟨U, hU, hqU, hu⟩ := hv
    obtain ⟨V, hV, hqV, hw⟩ := hw
    exact ⟨U ∩ V, hU.inter hV, subset_inter hqU hqV,
      (hu.mono inter_subset_left).prodMk (hw.mono inter_subset_right)⟩
  · intro j hj x hx
    rw [iteratedFDeriv_prodMk (patchContDiffAt hv hx) (patchContDiffAt hw hx) (by simp),
      ContinuousMultilinearMap.opNorm_prod, mul_max_of_nonneg _ _ (pow_nonneg hr _)]
    exact max_le_max (hC j hj x hx) (hD j hj x hx)

private theorem patchNormalJet (Ω : Domain d) (N : ℕ) :
    ∃ K > 0, ∀ r, 0 < r → r ≤ 1 → ScaledDerivBound N r (boundary Ω) K Ω.normal := by
  classical
  obtain ⟨U, hU, hsub, hs⟩ := Ω.smoothNormal
  have hb := Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have h (j : ℕ) : ∃ B ≥ 0, ∀ x ∈ boundary Ω, ‖iteratedFDeriv ℝ j Ω.normal x‖ ≤ B := by
    have hcont : ContinuousOn (iteratedFDeriv ℝ j Ω.normal) (boundary Ω) :=
      ((hs.continuousOn_iteratedFDerivWithin (m := j) (by simp) hU.uniqueDiffOn).congr
        (fun x hx => (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
          ((hs.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) hx).symm)).mono hsub
    obtain ⟨B, hB⟩ := hb.exists_bound_of_continuousOn hcont
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  choose B hB hmax using h
  let S := Finset.range (N + 1)
  refine ⟨1 + ∑ j ∈ S, B j, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => hB j), ?_⟩
  intro r hr hr1 j hj x hx
  calc
    _ ≤ ‖iteratedFDeriv ℝ j Ω.normal x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1)
    _ ≤ B j := hmax _ _ hx
    _ ≤ _ := (Finset.single_le_sum (f := B) (fun k _ => hB k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)

private theorem patchApplyJet {Q : Set (Point d)} {v : Point d → Point d →L[ℝ] Value m}
    {w : Point d → Point d} (hv : SmoothNear Q v) (hw : SmoothNear Q w) {N : ℕ} {r C D : ℝ}
    (hr : 0 < r) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hC : ScaledDerivBound N r Q C v) (hD : ScaledDerivBound N r Q D w) :
    SmoothNear Q (fun x => v x (w x)) ∧
      ScaledDerivBound N r Q (2 ^ N * C * D) (fun x => v x (w x)) := by
  constructor
  · obtain ⟨U, hU, hqU, hu⟩ := hv
    obtain ⟨V, hV, hqV, hw⟩ := hw
    exact ⟨U ∩ V, hU.inter hV, subset_inter hqU hqV,
      (hu.mono inter_subset_left).clm_apply (hw.mono inter_subset_right)⟩
  · intro j hj x hx
    obtain ⟨U, hU, huQ, hu⟩ := hv
    obtain ⟨V, hV, hvQ, hw⟩ := hw
    have ho := hU.inter hV
    have hxo : x ∈ U ∩ V := ⟨huQ hx, hvQ hx⟩
    have h := norm_iteratedFDerivWithin_clm_apply (hu.mono inter_subset_left)
      (hw.mono inter_subset_right) ho.uniqueDiffOn hxo (show (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    have he {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        {f : Point d → Y} (hf : ContDiffOn ℝ ∞ f (U ∩ V)) (i : ℕ) :
        iteratedFDerivWithin ℝ i f (U ∩ V) x = iteratedFDeriv ℝ i f x :=
      iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
        ((hf.contDiffAt (ho.mem_nhds hxo)).of_le (by simp)) hxo
    simp only [he (hu.mono inter_subset_left), he (hw.mono inter_subset_right),
      he ((hu.mono inter_subset_left).clm_apply (hw.mono inter_subset_right))] at h
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le _)).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * D) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [show r ^ j = r ^ i * r ^ (j - i) by rw [← pow_add, Nat.add_sub_of_le hij]]
        calc
          _ = (j.choose i : ℝ) * ((r ^ i * ‖iteratedFDeriv ℝ i v x‖) *
              (r ^ (j - i) * ‖iteratedFDeriv ℝ (j - i) w x‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (hC i (hij.trans hj) x hx)
            (hD (j - i) (by omega) x hx) (mul_nonneg (pow_nonneg hr.le _) (norm_nonneg _)) hC₀)
            (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ j * C * D := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hj) hC₀) hD₀

private theorem patchLocal (loc : LocalSmoothEstimate.Stmt) (Ω : Domain d) (H : Tensor d m)
    {ell : ℝ} (N : ℕ) (hd : 2 ≤ d) (hH : Elliptic ell (fun _ => H)) :
    ∃ K > 0, ∀ (bc : BoundaryCondition) (p : Point d) (r : ℝ) (f : Value m) (u : Field d m),
      p ∈ boundary Ω → 0 < r → r ≤ 1 →
      SmoothNear (closure Ω.interior) u →
      EqOn (ellipticOp (fun _ => H) u) (fun _ => f) (Ω.interior ∩ ball p r) →
      HasBoundaryCondition bc (boundary Ω) Ω.normal (fun _ => H) u 0 →
      let Q := boundary Ω ∩ ball p (r / 2)
      let μ := volume.restrict (Ω.interior ∩ ball p r)
      SmoothNear Q (rateTestWeight Ω bc u) ∧ ScaledDerivBound N r Q
        (K * (r ^ (-(d : ℝ) / 2) * normLp 2 μ (gradVec u) +
          r ^ (-(d : ℝ) / 2) * normLp 2 μ (patchValue Ω bc u) + ‖f‖))
        (rateTestWeight Ω bc u) := by
  obtain ⟨M, hM, hcoeff⟩ := patchCoefficientBound H
  obtain ⟨A, hA, hloc⟩ := loc (m := m) Ω (N + 1) hd ell M hH.1 hM
  obtain ⟨D, hD, hdir⟩ := CapZeroPoincare.proof (d := d) hd
  obtain ⟨P, hP, hmean⟩ := ConvexMeanPoincare.proof (d := d) hd
  obtain ⟨T, hT, hn⟩ := patchNormalJet Ω N
  let K₀ := A * (1 + D + 2 * P)
  let K := K₀ * (1 + ‖patchPack d m‖ + 2 ^ N * T)
  refine ⟨K, by dsimp [K, K₀]; positivity, ?_⟩
  intro bc p r f u hp hr hr1 hu hf hb
  let U := Ω.interior ∩ ball p r
  let Q := boundary Ω ∩ ball p (r / 2)
  let μ := volume.restrict U
  let b := r ^ (-(d : ℝ) / 2)
  let V := patchValue Ω bc u
  let X := b * normLp 2 μ (gradVec u) + b * normLp 2 μ V + ‖f‖
  change SmoothNear Q _ ∧ ScaledDerivBound N r Q (K * X) _
  have hb₀ : 0 ≤ b := Real.rpow_nonneg hr.le _
  have hX : 0 ≤ X := add_nonneg (add_nonneg (mul_nonneg hb₀ lpNorm_nonneg)
    (mul_nonneg hb₀ lpNorm_nonneg)) (norm_nonneg _)
  have hsQ : Q ⊆ closure Ω.interior := fun _ hy => frontier_subset_closure hy.1
  have hsU : closure U ⊆ closure Ω.interior := closure_mono inter_subset_left
  have hGet (v : Field d m) (hv : SmoothNear (closure U) v)
      (he : EqOn (ellipticOp (fun _ => H) v) (fun _ => f) U)
      (hn' : HasBoundaryCondition bc (frontier Ω.interior ∩ ball p r) Ω.normal (fun _ => H) v 0) :
      ScaledDerivBound (N + 1) r Q (A * (b * normLp 2 μ v + r ^ 2 * ‖f‖)) v := by
    have hh := hloc Ω.interior Ω.normal (patchReference Ω) bc p r (fun _ => H)
      (fun _ => f) 0 v ‖f‖ 0 (frontier_subset_closure hp) hr (Or.inl (hr1.trans (by norm_num)))
      hH (norm_nonneg _) le_rfl (fun i j α β => patchSmoothConst _ (H i j α β))
      (hcoeff _ _ _) hv (patchSmoothConst _ f) (patchSmoothConst _ (0 : Value m))
      (patchConstantJet _ _ _ f le_rfl) (patchConstantJet _ _ _ (0 : Value m) (by simp)) he hn'
    have hj := hh.2
    cases bc <;> simp only [add_zero, mul_zero] at hj <;>
      exact fun j hj' x hx => hj j hj' x ⟨hsQ hx, hx.2⟩
  have hShift (c : Value m) (hc : bc = .dirichlet → c = 0) :
      EqOn (ellipticOp (fun _ => H) (fun x => u x - c)) (fun _ => f) U ∧
      HasBoundaryCondition bc (frontier Ω.interior ∩ ball p r) Ω.normal (fun _ => H)
        (fun x => u x - c) 0 := by
    constructor
    · have he (i : Fin d) : flux (fun _ => H) (fun x => u x - c) i = flux (fun _ => H) u i := by
        funext x
        simp only [flux, derivCoord, fderiv_sub_const]
      intro z hz
      calc
        _ = ellipticOp (fun _ => H) u z := by simp only [ellipticOp, he]
        _ = _ := hf hz
    · cases bc with
      | dirichlet =>
        rw [hc rfl]
        intro x hx
        exact (sub_zero _).trans (hb hx.1)
      | conormal =>
        exact fun x hx => by
          simpa only [conormal, flux, derivCoord, fderiv_sub_const] using hb x hx.1
  obtain ⟨c, hc, hpu⟩ : ∃ c : Value m, (bc = .dirichlet → c = 0) ∧
      normLp 2 μ (fun x => u x - c) ≤ (D + 2 * P) * r * normLp 2 μ (gradVec u) := by
    cases bc with
    | dirichlet =>
      have hp' := hdir Ω Ω.interior Ω.normal (patchReference Ω) p hp r hr u
        (patchSmoothMono hu hsU) (fun _ hx => hb hx.1)
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [sub_zero]
      exact hp'.2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr.le) lpNorm_nonneg)
    | conormal =>
      have hdiam x (hx : x ∈ U) y (hy : y ∈ U) : dist x y ≤ 2 * r := by
        have hx' := mem_ball.mp hx.2
        have hy' := mem_ball.mp hy.2
        have ht := dist_triangle x p y
        rw [dist_comm p y] at ht
        linarith
      have hp' := hmean U (2 * r) ((patchOpen Ω).inter isOpen_ball)
        (patchCapNonempty Ω hp hr) (Ω.convex.inter (convex_ball _ _))
        (by positivity) hdiam u (patchSmoothMono hu hsU)
      refine ⟨volumeMean U u, by simp, hp'.2.2.2.trans ?_⟩
      rw [show P * (2 * r) = (2 * P) * r by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hr.le) lpNorm_nonneg
  have hw := hGet (fun x => u x - c) (patchSmoothSub (patchSmoothMono hu hsU) c)
    (hShift c hc).1 (hShift c hc).2
  have hfder : ScaledDerivBound N r Q (K₀ * X) (fderiv ℝ u) := by
    intro j hj x hx
    have h := hw (j + 1) (by omega) x hx
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x => u x - c) = fderiv ℝ u from
      funext fun _ => fderiv_sub_const c, pow_succ, mul_right_comm] at h
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_comm r]
    refine h.trans ?_
    have hG := mul_le_mul_of_nonneg_left hpu hb₀
    have hR : r ^ 2 * ‖f‖ ≤ ‖f‖ * r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (mul_nonneg hr.le (norm_nonneg f))]
    dsimp [K₀, X]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hG hR) hA.le,
      mul_nonneg (mul_nonneg (mul_nonneg hA.le hb₀)
        (show 0 ≤ normLp 2 μ (gradVec u) from lpNorm_nonneg)) hr.le,
      mul_nonneg (mul_nonneg (mul_nonneg hA.le (norm_nonneg f)) (add_nonneg hD.le (by positivity : 0 ≤ 2 * P))) hr.le,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA.le (by positivity : 0 ≤ 1 + D + 2 * P)) hb₀)
        (show 0 ≤ normLp 2 μ V from lpNorm_nonneg)) hr.le]
  have hK₀ : 0 ≤ K₀ * X := by dsimp [K₀]; positivity
  have hs := patchSmoothMono hu hsQ
  cases bc with
  | dirichlet =>
    have h := patchApplyJet (patchSmoothFDeriv hs) (patchSmoothMono Ω.smoothNormal inter_subset_left)
      hr hK₀ hT.le hfder (fun j hj x hx => hn r hr hr1 j hj x hx.1)
    obtain ⟨hs', hb'⟩ := patchPair h.1 (patchSmoothConst Q (0 : Vec (Fin d × Fin m))) hr.le
      h.2 (patchConstantJet Q r N (0 : Vec (Fin d × Fin m)) (M := 0) (by simp))
    refine ⟨hs', fun j hj x hx => (hb' j hj x hx).trans ?_⟩
    apply max_le
    · dsimp [K]
      nlinarith [mul_nonneg hK₀ (show 0 ≤ 1 + ‖patchPack d m‖ by positivity)]
    · dsimp [K]; positivity
  | conormal =>
    have hsV : SmoothNear Q V := patchSmoothSub hs _
    have hV := hGet V (patchSmoothSub (patchSmoothMono hu hsU) _)
      (hShift (surfaceMean Ω u) (by simp)).1 (hShift (surfaceMean Ω u) (by simp)).2
    have hvb : ScaledDerivBound N r Q (K₀ * X) V := by
      intro j hj x hx
      refine (hV j (by omega) x hx).trans ?_
      have hR : r ^ 2 * ‖f‖ ≤ ‖f‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1)
      have hY : b * normLp 2 μ V + r ^ 2 * ‖f‖ ≤ X :=
        (add_le_add le_rfl hR).trans (by
          dsimp [X]
          linarith [mul_nonneg hb₀ (show 0 ≤ normLp 2 μ (gradVec u) from lpNorm_nonneg)])
      exact (mul_le_mul_of_nonneg_left hY hA.le).trans
        (mul_le_mul_of_nonneg_right (by dsimp [K₀]; nlinarith [mul_nonneg hA.le hD.le, mul_nonneg hA.le hP.le]) hX)
    have hgrad : ScaledDerivBound N r Q (‖patchPack d m‖ * (K₀ * X)) (gradVec u) := by
      intro j hj x hx
      change r ^ j * ‖iteratedFDeriv ℝ j ((patchPack d m) ∘ fderiv ℝ u) x‖ ≤ _
      refine (mul_le_mul_of_nonneg_left ((patchPack d m).norm_iteratedFDeriv_comp_left
        (patchContDiffAt (patchSmoothFDeriv hs) hx) (show (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp))
          (pow_nonneg hr.le _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hfder j hj x hx) (norm_nonneg _)
    obtain ⟨hs', hb'⟩ := patchPair hsV (patchSmoothGrad hs) hr.le hvb hgrad
    refine ⟨hs', fun j hj x hx => (hb' j hj x hx).trans ?_⟩
    apply max_le <;> dsimp [K]
    · nlinarith [mul_nonneg hK₀ (norm_nonneg (patchPack d m)),
        mul_nonneg hK₀ (show 0 ≤ (2 : ℝ) ^ N * T by positivity)]
    · nlinarith [mul_nonneg hK₀ (show 0 ≤ 1 + (2 : ℝ) ^ N * T by positivity)]

private theorem patchCentered (trace : DomainTrace.Stmt) (Ω : Domain d) (hd : 2 ≤ d) :
    ∃ K ≥ 1, ∀ (bc : BoundaryCondition) (u : Field d m) (a : ℝ), 0 ≤ a →
      SmoothNear (closure Ω.interior) u → normLp 2 (bulk Ω) u ≤ a →
      normLp 2 (bulk Ω) (fderiv ℝ u) ≤ a →
      SmoothNear (closure Ω.interior) (patchValue Ω bc u) ∧
        normLp 2 (bulk Ω) (patchValue Ω bc u) ≤ K * a ∧
        normLp 2 (bulk Ω) (fderiv ℝ (patchValue Ω bc u)) ≤ K * a := by
  obtain ⟨_, _, hball⟩ := RatePatchGeometry.surface_ball_bound Ω hd
  let := RatePatchGeometry.surface_finite Ω hball
  obtain ⟨T, hT, htrace⟩ := trace Ω hd
  let B := normLp 2 (bulk Ω) (fun _ => (1 : ℝ))
  let L := ((surface Ω).real univ)⁻¹ * normLp 2 (surface Ω) (fun _ => (1 : ℝ))
  have hB : 0 ≤ B := lpNorm_nonneg
  have hL : 0 ≤ L := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) lpNorm_nonneg
  refine ⟨1 + (L * (2 * T + 1)) * B, le_add_of_nonneg_right (by positivity), ?_⟩
  intro bc u a ha hu hU hDu
  have hK : 1 ≤ 1 + (L * (2 * T + 1)) * B := le_add_of_nonneg_right (by positivity)
  cases bc with
  | dirichlet =>
    refine ⟨patchSmoothConst _ (0 : Value m), ?_, ?_⟩
    · simpa [patchValue, normLp] using mul_nonneg (zero_le_one.trans hK) ha
    · rw [show fderiv ℝ (patchValue Ω .dirichlet u) = 0 from funext fun _ => fderiv_const_apply _]
      simpa [normLp] using mul_nonneg (zero_le_one.trans hK) ha
  | conormal =>
    obtain ⟨hm, _, hs, htraceSq⟩ := htrace u hu
    have hsq : normLp 2 (surface Ω) u ^ 2 ≤ ((2 * T + 1) * a) ^ 2 := by
      refine htraceSq.trans ?_
      have h : normLp 2 (bulk Ω) u * normLp 2 (bulk Ω) (fderiv ℝ u) +
          normLp 2 (bulk Ω) u ^ 2 ≤ 2 * a ^ 2 := by
        nlinarith [mul_le_mul hU hDu (show 0 ≤ normLp 2 (bulk Ω) (fderiv ℝ u) from lpNorm_nonneg) ha,
          pow_le_pow_left₀ (show 0 ≤ normLp 2 (bulk Ω) u from lpNorm_nonneg) hU 2]
      exact (mul_le_mul_of_nonneg_left h hT.le).trans
        (by nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg T), sq_nonneg a])
    have hsm : ‖surfaceMean Ω u‖ ≤ (L * (2 * T + 1)) * a := by
      have hh := (sq_le_sq₀ (show 0 ≤ normLp 2 (surface Ω) u from lpNorm_nonneg)
        (show 0 ≤ (2 * T + 1) * a by positivity)).mp hsq
      exact (patchMeanBound hs).trans (by
        change L * normLp 2 (surface Ω) u ≤ _
        rw [mul_assoc L]
        exact mul_le_mul_of_nonneg_left hh hL)
    have hv : normLp 2 (bulk Ω) (centerSurface Ω u) ≤
        normLp 2 (bulk Ω) u + ‖surfaceMean Ω u‖ * B := by
      rw [show ‖surfaceMean Ω u‖ * B = normLp 2 (bulk Ω) (fun _ => surfaceMean Ω u)
        from (patchConstNorm _ _).symm]
      change normLp 2 (bulk Ω) (fun x => u x - surfaceMean Ω u) ≤ _
      have h := lpNorm_sub_le (g := fun _ => surfaceMean Ω u) hm (by norm_num)
      rw [show (u - fun _ => surfaceMean Ω u) = (fun x => u x - surfaceMean Ω u)
        from funext fun _ => Pi.sub_apply ..] at h
      simpa only [normLp, patchExponent] using h
    refine ⟨patchSmoothSub hu _, hv.trans ?_, ?_⟩
    · exact (add_le_add hU (mul_le_mul_of_nonneg_right hsm hB)).trans_eq (by ring)
    · rw [show fderiv ℝ (patchValue Ω .conormal u) = fderiv ℝ u from
        funext fun _ => fderiv_sub_const (surfaceMean Ω u)]
      exact hDu.trans (le_mul_of_one_le_left ha hK)

/-- The patch estimate with the pending elliptic and trace estimates as inputs.
The adjoint source on each cap is the constant from the volume centering. -/
public theorem RatePatchTests.of_inputs (h2 : GlobalSmoothH2.Stmt) (hloc : LocalSmoothEstimate.Stmt) :
    RatePatchTests.Stmt := by
  classical
  intro d m Ω H ell N B hd hH
  let H' : Tensor d m := adjoint (fun _ => H) 0
  have hH' : Elliptic ell (fun _ => H') :=
    (CellAdjointCoefficients.proof d m ell (fun _ => H)).1 hH
  obtain ⟨δ, J, hδ, hδ₁, hJ, hcap⟩ := patchCapSum CollarRayTrace.proof Ω hd
  obtain ⟨A, hA, hmass⟩ := patchMassSum Ω hd
  obtain ⟨L, hL, hlocal⟩ := patchLocal hloc Ω H' N hd hH'
  obtain ⟨E, hE, hglobal⟩ := patchGlobal h2 Ω H' hd hH'
  obtain ⟨S, hS, hsource⟩ := patchSource (m := m) Ω
  obtain ⟨T, hT, hcenter⟩ := patchCentered (m := m) DomainTrace.proof Ω hd
  let W := T * (E * S)
  have hW : 0 < W := mul_pos (zero_lt_one.trans_le hT) (mul_pos hE hS)
  let k := 10 ^ N * L
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨δ, 1 + 10 ^ (d - 1) * (3 * k ^ 2) * (4 * (J * B) * W ^ 2 + (A * B) * S ^ 2),
    hδ, hδ₁, by positivity, ?_⟩
  intro good h A' P hh hsmall hover bc F u hF _ hsup hu
  obtain ⟨hFM, hs, hf, hc⟩ := hsource bc F hF
  let f₀ := patchForce Ω bc F
  let q := normLp 2 (bulk Ω) F
  have hq : 0 ≤ q := lpNorm_nonneg
  obtain ⟨hU, hG, hDu, hDG⟩ := hglobal bc (rateAdjointSource Ω bc F) u hs hu
  have hE' : E * normLp 2 (bulk Ω) (rateAdjointSource Ω bc F) ≤ E * S * q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hf hE.le
  obtain ⟨hV, hv, hdv⟩ := hcenter bc u (E * S * q) (by positivity) hu.1
    (hU.trans hE') (hDu.trans hE')
  let r x := P.scale x / 10
  let μ x := volume.restrict (Ω.interior ∩ ball x (r x))
  let b x := r x ^ (-(d : ℝ) / 2) * normLp 2 (μ x) (gradVec u)
  let v x := r x ^ (-(d : ℝ) / 2) * normLp 2 (μ x) (patchValue Ω bc u)
  have hr x (hx : x ∈ P.centers) : x ∈ boundary Ω ∧ 0 < r x ∧ r x ≤ δ :=
    ⟨P.center_mem x hx, by dsimp [r]; linarith [P.lower x],
      by dsimp [r]; linarith [hsmall x hx]⟩
  have ho (y : Point d) : (P.centers.filter fun x => y ∈ ball x (2 * r x)).card ≤ B := by
    simp only [show ∀ x, 2 * r x = P.scale x / 5 by intro x; dsimp [r]; ring]
    exact hover y
  have hjets x (hx : x ∈ P.centers) := hlocal bc x (r x) f₀ u (hr x hx).1 (hr x hx).2.1
    ((hr x hx).2.2.trans hδ₁) hu.1 (by
      intro z hz
      have hz' : z ∈ closedBall (P.tangentPoint x) (3 * P.scale x) := by
        have h₁ := dist_triangle z x (P.tangentPoint x)
        have h₂ := (P.witness x hx).2.1
        have h₃ := mem_ball.mp hz.2
        change dist z x < P.scale x / 10 at h₃
        exact mem_closedBall.mpr (by linarith [P.lower x])
      have hzero : F z = 0 := image_eq_zero_of_notMem_tsupport (fun hzF =>
        (hsup hzF).2 (mem_iUnion₂.mpr ⟨x, hx, hz'⟩))
      change ellipticOp (adjoint (fun _ => H)) u z = f₀
      rw [hu.2.1 hz.1]
      cases bc <;> simp [rateAdjointSource, patchForce, f₀, hzero]) hu.2.2.1
  refine ⟨fun x => k * (b x + v x + ‖f₀‖), hFM, ?_, ?_⟩
  · intro x hx
    have hx₀ := (hr x hx).2.1
    have hX : 0 ≤ b x + v x + ‖f₀‖ := by
      exact add_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hx₀.le _) lpNorm_nonneg)
        (mul_nonneg (Real.rpow_nonneg hx₀.le _) lpNorm_nonneg)) (norm_nonneg _)
    have he : r x / 2 = P.scale x / 20 := by dsimp [r]; ring
    have hjet := hjets x hx
    rw [he] at hjet
    refine ⟨mul_nonneg hk.le hX, hjet.1, ?_⟩
    intro j hj z hz
    have hhj := hjet.2 j hj z hz
    rw [show P.scale x = 10 * r x by dsimp [r]; ring, mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hhj (pow_nonneg (by norm_num : 0 ≤ (10 : ℝ)) _)).trans ?_
    change (10 : ℝ) ^ j * (L * (b x + v x + ‖f₀‖)) ≤ k * (b x + v x + ‖f₀‖)
    dsimp only [k]
    rw [mul_assoc ((10 : ℝ) ^ N)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hL.le hX)
  · have hglobal' z (hz' : z ≤ E * S * q) : z ≤ W * q := by
      refine hz'.trans ?_
      change E * S * q ≤ (T * (E * S)) * q
      rw [mul_assoc T]
      exact le_mul_of_one_le_left (by positivity) hT
    have hb := hcap (gradVec u) (patchSmoothGrad hu.1) P.centers r B hr ho
    have hv' := hcap (patchValue Ω bc u) hV P.centers r B hr ho
    have ha := hmass P.centers r B (fun x hx => ⟨(hr x hx).1, (hr x hx).2.1,
      (hr x hx).2.2.trans hδ₁⟩) ho
    have hsquare (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ W * q) : z ^ 2 ≤ (W * q) ^ 2 :=
      pow_le_pow_left₀ hz hz' 2
    change (∑ x ∈ P.centers, r x ^ (d - 1) * b x ^ 2) ≤ _ at hb
    change (∑ x ∈ P.centers, r x ^ (d - 1) * v x ^ 2) ≤ _ at hv'
    have hsum := add_le_add (hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hsquare _ lpNorm_nonneg (hglobal' _ (hG.trans hE')))
        (hsquare _ lpNorm_nonneg (hglobal' _ (hDG.trans hE'))))
      (by positivity))) (hv'.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hsquare _ lpNorm_nonneg (by simpa only [W, mul_assoc] using hv))
          (hsquare _ lpNorm_nonneg (by simpa only [W, mul_assoc] using hdv))) (by positivity)))
    have hconst := mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg f₀) hc 2)
      (sq_nonneg _) (by positivity : 0 ≤ A * B)
    calc
      _ ≤ ∑ x ∈ P.centers, (10 ^ (d - 1) * (3 * k ^ 2)) *
          (r x ^ (d - 1) * b x ^ 2 + r x ^ (d - 1) * v x ^ 2 +
            r x ^ (d - 1) * ‖f₀‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [show P.scale x = 10 * r x by dsimp [r]; ring, mul_pow, mul_pow]
        have hi : (b x + v x + ‖f₀‖) ^ 2 ≤ 3 * (b x ^ 2 + v x ^ 2 + ‖f₀‖ ^ 2) := by
          nlinarith [sq_nonneg (b x - v x), sq_nonneg (b x - ‖f₀‖), sq_nonneg (v x - ‖f₀‖)]
        have ht := mul_le_mul_of_nonneg_left hi
          (show 0 ≤ (10 : ℝ) ^ (d - 1) * (r x ^ (d - 1)) * k ^ 2 by have := (hr x hx).2.1; positivity)
        convert ht using 1 <;> ring
      _ ≤ _ := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hb' := mul_le_mul_of_nonneg_left (add_le_add hsum hconst)
          (show 0 ≤ (10 : ℝ) ^ (d - 1) * (3 * k ^ 2) by positivity)
        exact hb'.trans (by ring_nf; nlinarith [sq_nonneg q])

end BoundaryLayers
