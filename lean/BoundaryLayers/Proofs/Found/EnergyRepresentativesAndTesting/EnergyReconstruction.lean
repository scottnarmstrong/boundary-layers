/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.EnergyCore
public import BoundaryLayers.Statements.Found.Loads
public import BoundaryLayers.Statements.Found.Class
public import BoundaryLayers.Statements.Found.Density
public import BoundaryLayers.Statements.Found.Poincare
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.EnergyRepresentativesAndTesting.WeakConstants
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Reconstruction in the gradient completion, as used in SLN L558–565 and
L629–637 and in PROOF §1.2. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

namespace BoundaryLayers

variable {d m : ℕ}

private theorem smoothNear_global {s : Set (Point d)} {u : Field d m}
    (hu : ContDiff ℝ ∞ u) : SmoothNear s u :=
  ⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩

private theorem energy_approx {D : Set (Point d)} {bc : BoundaryCondition}
    {W : FluxField d m} (hW : EnergyGradient bc D W) :
    ∃ (φ : ℕ → Field d m) (hφ : ∀ j, MemLp (gradVec (φ j)) 2 (volume.restrict D))
      (hw : MemLp W 2 (volume.restrict D)),
      (∀ j, EnergyTest bc D (φ j)) ∧
      Tendsto (fun j => (hφ j).toLp (gradVec (φ j))) atTop (𝓝 (hw.toLp W)) := by
  classical
  obtain ⟨hw, hcl⟩ := hW
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose φ htest hφ heq using hz
  exact ⟨φ, hφ, hw, htest, by simpa only [← heq] using hlim⟩

private theorem norm_toLp_eq {F : Type*} [NormedAddCommGroup F]
    {μ : Measure (Point d)} {f : Point d → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = normLp 2 μ f := by
  rw [Lp.norm_toLp, normLp, ← toReal_eLpNorm]
  simp [exponent]

private def changeMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure (Point d)} (h : μ ≤ ν) : Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using h)

private theorem changeMeasure_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure (Point d)} (h : μ ≤ ν) (z : Lp F 2 ν) :
    ⇑(changeMeasure h z) =ᵐ[μ] z :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ z

private theorem changeMeasure_toLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure (Point d)} (h : μ ≤ ν) {u : Point d → F} (hu : MemLp u 2 ν) :
    changeMeasure h (hu.toLp u) = (hu.mono_measure h).toLp u := by
  apply Lp.ext
  exact (changeMeasure_ae h _).trans
    (((Measure.absolutelyContinuous_of_le h).ae_eq hu.coeFn_toLp).trans
      (MemLp.coeFn_toLp _).symm)

private theorem tendsto_restrictLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure (Point d)} (h : μ ≤ ν) {u : ℕ → Point d → F} {v : Point d → F}
    (hu : ∀ j, MemLp (u j) 2 ν) (hv : MemLp v 2 ν)
    (ht : Tendsto (fun j => (hu j).toLp (u j)) atTop (𝓝 (hv.toLp v))) :
    Tendsto (fun j => ((hu j).mono_measure h).toLp (u j)) atTop
      (𝓝 ((hv.mono_measure h).toLp v)) := by
  simpa only [Function.comp_def, changeMeasure_toLp] using
    ((changeMeasure h).continuous.tendsto (hv.toLp v)).comp ht

private theorem inner_toLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure (Point d)} {f g : Point d → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  have heq : (fun x => inner ℝ (hf.toLp f x) (hg.toLp g x)) =ᵐ[μ]
      fun x => inner ℝ (f x) (g x) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hf' hg'
    rw [hf', hg']
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr heq,
    (L2.inner_def _ _).trans (integral_congr_ae heq)⟩

private theorem smooth_memLp_of_compactSupport {μ : Measure (Point d)}
    [IsFiniteMeasureOnCompacts μ] {φ : Field d m}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (i : Fin d) :
    MemLp φ 2 μ ∧ MemLp (derivCoord i φ) 2 μ := by
  refine ⟨hφ.continuous.memLp_of_hasCompactSupport hcs,
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport ?_⟩
  exact hcs.fderiv_apply ℝ (basis i)

private def rowMap (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => vec fun α => w (i, α)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem weakGradient_limit {S : Set (Point d)} {u : ℕ → Field d m}
    {Z : ℕ → FluxField d m} {v : Field d m} {W : FluxField d m}
    (h : ∀ j, HasWeakGradientOn S (u j) (Z j))
    (hv : MemLp v 2 (volume.restrict S)) (hw : MemLp W 2 (volume.restrict S))
    (hu : Tendsto (fun j => (h j).1.toLp (u j)) atTop (𝓝 (hv.toLp v)))
    (hZ : Tendsto (fun j => (h j).2.1.toLp (Z j)) atTop (𝓝 (hw.toLp W))) :
    HasWeakGradientOn S v W := by
  let μ := (volume : Measure (Point d)).restrict S
  refine ⟨hv, hw, ?_⟩
  intro i φ hφ
  obtain ⟨hφL, hdφ⟩ := smooth_memLp_of_compactSupport (μ := μ) hφ.1 hφ.2.1 i
  let R := (rowMap (m := m) i).compLpL 2 μ
  have hrow {Y : FluxField d m} (hy : MemLp Y 2 μ) :
      ⇑(R (hy.toLp Y)) =ᵐ[μ] fluxRow Y i := by
    filter_upwards [(rowMap (m := m) i).coeFn_compLpL (hy.toLp Y), hy.coeFn_toLp]
      with x hr hx
    exact hr.trans (congrArg (rowMap i) hx)
  have hp {Y : FluxField d m} (hy : MemLp Y 2 μ) :
      Integrable (fun x => inner ℝ (fluxRow Y i x) (φ x)) μ ∧
        inner ℝ (R (hy.toLp Y)) (hφL.toLp φ) = ∫ x in S, inner ℝ (fluxRow Y i x) (φ x) := by
    have hr := hrow hy
    have hid : (fun x => inner ℝ (R (hy.toLp Y) x) (hφL.toLp φ x)) =ᵐ[μ]
        fun x => inner ℝ (fluxRow Y i x) (φ x) := by
      filter_upwards [hr, hφL.coeFn_toLp] with x hx hx'
      rw [hx, hx']
    exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr hid,
      (L2.inner_def _ _).trans (integral_congr_ae hid)⟩
  refine ⟨(inner_toLp hv hdφ).1, (hp hw).1, ?_⟩
  rw [← (inner_toLp hv hdφ).2, ← (hp hw).2]
  apply tendsto_nhds_unique (hu.inner tendsto_const_nhds)
  have ht : Tendsto (fun j => -inner ℝ (R ((h j).2.1.toLp (Z j))) (hφL.toLp φ))
      atTop (𝓝 (-inner ℝ (R (hw.toLp W)) (hφL.toLp φ))) :=
    (((R.continuous.tendsto _).comp hZ).inner
    (tendsto_const_nhds (x := hφL.toLp φ))).neg
  refine ht.congr (fun j => ?_)
  simpa only [Function.comp_def, (hp ((h j).2.1)).2, (inner_toLp (h j).1 hdφ).2]
    using ((h j).2.2 i φ hφ).2.2.symm


private theorem gradVec_sub {u v : Field d m} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    gradVec (u - v) = gradVec u - gradVec v := by
  funext x
  apply WithLp.ofLp_injective 2
  ext ⟨i, α⟩
  simp [gradVec, derivCoord, vec,
    fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]

private theorem gradVec_sub_const {u : Field d m} (hu : ContDiff ℝ ∞ u) (c : Value m) :
    gradVec (fun x => u x - c) = gradVec u := by
  rw [show (fun x => u x - c) = u - Function.const _ c from rfl, gradVec_sub hu (v := Function.const _ c) contDiff_const]
  have hz : gradVec (Function.const (Point d) c) = 0 := by
    funext x
    apply WithLp.ofLp_injective 2
    ext ⟨i, α⟩
    simp [gradVec, derivCoord, vec]
  rw [hz, sub_zero]

private theorem test_zero_frontier {D : Set (Point d)} (hD : IsOpen D) {u : Field d m}
    (hu : EnergyTest .dirichlet D u) : EqOn u 0 (frontier D) := by
  intro x hx
  exact image_eq_zero_of_notMem_tsupport fun hs =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hx (hu.2.2 rfl hs)

private abbrev LocalLp (S : Set (Point d)) (m : ℕ) := Lp (Value m) 2 (volume.restrict S)

private def anchorMap {B S : Set (Point d)}
    (hBS : B ⊆ S) [IsFiniteMeasure ((volume : Measure (Point d)).restrict B)]
    [IsFiniteMeasure ((volume : Measure (Point d)).restrict S)] :
    LocalLp S m →L[ℝ] LocalLp S m :=
  ContinuousLinearMap.id ℝ _ -
    (Lp.constL (p := 2) (μ := volume.restrict S) ℝ).comp
      (((volume B).toReal⁻¹ •
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := Value m)).lpPairing
          (volume.restrict B) 2 2 (Lp.const 2 (volume.restrict B) (1 : ℝ)))).comp
          (changeMeasure (Measure.restrict_mono hBS le_rfl)))

private theorem anchorMap_ae {B S : Set (Point d)} (hBS : B ⊆ S)
    [IsFiniteMeasure ((volume : Measure (Point d)).restrict B)]
    [IsFiniteMeasure ((volume : Measure (Point d)).restrict S)]
    {v : Field d m} (hv : MemLp v 2 (volume.restrict S)) :
    ⇑(anchorMap hBS (hv.toLp v)) =ᵐ[volume.restrict S] fun x => v x - volumeMean B v := by
  let ν := (volume : Measure (Point d)).restrict B
  let μ := (volume : Measure (Point d)).restrict S
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := Value m)).lpPairing ν 2 2
  let z := changeMeasure (F := Value m) (Measure.restrict_mono hBS le_rfl) (hv.toLp v)
  let c := (volume B).toReal⁻¹ • L (Lp.const 2 ν (1 : ℝ)) z
  have hz : ⇑z =ᵐ[ν] v := by
    rw [show z = _ from changeMeasure_toLp (Measure.restrict_mono hBS le_rfl) hv]
    exact MemLp.coeFn_toLp _
  have hc : c = volumeMean B v := by
    dsimp only [c, L, volumeMean]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := 2) (μ := ν) (c := (1 : ℝ)), hz] with x h1 hx
    rw [h1, hx]
    exact one_smul ℝ _
  change ⇑(hv.toLp v - Lp.const 2 μ c) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (hv.toLp v) (Lp.const 2 μ c), hv.coeFn_toLp,
    Lp.coeFn_const (p := 2) (μ := μ) (c := c)] with x hsub hx hcx
  rw [hsub, Pi.sub_apply, hx, hcx, Function.const_apply, hc]

private theorem volumeMean_sub_const {B : Set (Point d)} {v : Field d m}
    (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤) (hv : Integrable v (volume.restrict B))
    (c : Value m) :
    volumeMean B (fun x => v x - c) = volumeMean B v - c := by
  have : IsFiniteMeasure ((volume : Measure (Point d)).restrict B) :=
    isFiniteMeasure_restrict.mpr hBt
  have hpos := ENNReal.toReal_pos hB0 hBt
  rw [volumeMean, volumeMean,
    show (fun x => v x - c) = v - Function.const _ c from rfl,
    show integral (volume.restrict B) (v - Function.const _ c) =
        (∫ x in B, v x) - ∫ _x in B, c from
      integral_sub hv (integrable_const c), integral_const,
    Measure.real, Measure.restrict_apply_univ, smul_sub, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

private theorem volumeMean_sub {B : Set (Point d)} {u v : Field d m}
    (hu : Integrable u (volume.restrict B)) (hv : Integrable v (volume.restrict B)) :
    volumeMean B (u - v) = volumeMean B u - volumeMean B v := by
  simp [volumeMean, integral_sub hu hv, smul_sub]

private theorem cauchy_of_gradient_bound {S : Set (Point d)}
    {u : ℕ → Field d m} {Z : ℕ → FluxField d m}
    (hu : ∀ j, MemLp (u j) 2 (volume.restrict S))
    (hZ : ∀ j, MemLp (Z j) 2 (volume.restrict S))
    (hc : CauchySeq (fun j => (hZ j).toLp (Z j)))
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i j, normLp 2 (volume.restrict S) (u i - u j) ≤
      K * normLp 2 (volume.restrict S) (Z i - Z j)) :
    CauchySeq (fun j => (hu j).toLp (u j)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / (K + 1)) (by positivity)
  refine ⟨N, fun i hi j hj => ?_⟩
  have hdist := hN i hi j hj
  rw [dist_eq_norm, ← MemLp.toLp_sub, norm_toLp_eq] at hdist ⊢
  calc
    normLp 2 (volume.restrict S) (u i - u j) ≤
        K * normLp 2 (volume.restrict S) (Z i - Z j) := hb i j
    _ ≤ (K + 1) * normLp 2 (volume.restrict S) (Z i - Z j) :=
      mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg
    _ < ε := (lt_div_iff₀' (by positivity : 0 < K + 1)).mp hdist


private theorem dirichlet_cap_bound (hP : CapZeroPoincare.Stmt)
    {Ω : Domain d} {D : Set (Point d)} {n : Point d → Point d}
    (hd : 2 ≤ d) (hD : IsOpen D) (hclass : InDomainClass Ω D n)
    {p : Point d} (hp : p ∈ frontier D) {r : ℝ} (hr : 0 < r)
    (φ : ℕ → Field d m) (hφ : ∀ j, EnergyTest .dirichlet D (φ j)) :
    ∃ K ≥ 0, ∀ i j, normLp 2 (volume.restrict (D ∩ ball p r)) (φ i - φ j) ≤
      K * normLp 2 (volume.restrict (D ∩ ball p r)) (gradVec (φ i) - gradVec (φ j)) := by
  obtain ⟨C, hC, hP⟩ := hP hd
  refine ⟨C * r, by positivity, fun i j => ?_⟩
  have hs := (hφ i).1.sub (hφ j).1
  have hz : EqOn (φ i - φ j) 0 (frontier D ∩ ball p r) := by
    intro x hx
    change φ i x - φ j x = 0
    rw [test_zero_frontier hD (hφ i) hx.1, test_zero_frontier hD (hφ j) hx.1]
    exact sub_zero _
  have hb := (hP Ω D n hclass p hp r hr (φ i - φ j) (smoothNear_global hs) hz).2.2
  rwa [gradVec_sub (hφ i).1 (hφ j).1] at hb

private theorem conormal_cap_bound (hP : ConvexMeanPoincare.Stmt)
    (hd : 2 ≤ d) {D B : Set (Point d)} (hD : IsOpen D) (hconv : Convex ℝ D)
    (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤)
    {p : Point d} {r : ℝ} (hr : 0 < r) (hBS : B ⊆ D ∩ ball p r)
    (φ : ℕ → Field d m) (hφ : ∀ j, EnergyTest .conormal D (φ j)) :
    ∃ K ≥ 0, ∀ i j,
      normLp 2 (volume.restrict (D ∩ ball p r))
        ((fun x => φ i x - volumeMean B (φ i)) - (fun x => φ j x - volumeMean B (φ j))) ≤
      K * normLp 2 (volume.restrict (D ∩ ball p r)) (gradVec (φ i) - gradVec (φ j)) := by
  let S := D ∩ ball p r
  let μ := (volume : Measure (Point d)).restrict S
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((isBounded_ball.subset inter_subset_right).measure_lt_top.ne)
  have : IsFiniteMeasure ((volume : Measure (Point d)).restrict B) :=
    isFiniteMeasure_restrict.mpr hBt
  let T := anchorMap (m := m) hBS
  obtain ⟨C, hC, hP⟩ := hP hd
  refine ⟨‖T‖ * (C * (2 * r)), by positivity, fun i j => ?_⟩
  let v := φ i - φ j
  let b := volumeMean S v
  have hv : ContDiff ℝ ∞ v := (hφ i).1.sub (hφ j).1
  have hS : S.Nonempty := (nonempty_iff_ne_empty.mpr (by
    intro he
    exact hB0 (he ▸ measure_empty))).mono hBS
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * r := by
    intro x hx y hy
    have h1 := mem_ball.mp hx.2
    have h2 := mem_ball.mp hy.2
    rw [dist_comm y p] at h2
    linarith [dist_triangle x p y]
  have hb := (hP S (2 * r) (hD.inter isOpen_ball) hS
    (hconv.inter (convex_ball _ _)) (by positivity) hdiam v (smoothNear_global hv)).2.2
  have hmem : MemLp (fun x => v x - b) 2 μ := by
    simpa [exponent, LpBound, S, μ, b] using hb.1
  have hint (j : ℕ) : Integrable (φ j) (volume.restrict B) :=
    (hφ j).1.continuous.integrable_of_hasCompactSupport (hφ j).2.1
  have hae : ⇑(T (hmem.toLp _)) =ᵐ[μ]
      (fun x => φ i x - volumeMean B (φ i)) - (fun x => φ j x - volumeMean B (φ j)) := by
    apply (anchorMap_ae hBS hmem).trans
    apply Filter.EventuallyEq.of_eq
    funext x
    rw [volumeMean_sub_const hB0 hBt ((hint i).sub (hint j)), volumeMean_sub (hint i) (hint j)]
    change φ i x - φ j x - b - (volumeMean B (φ i) - volumeMean B (φ j) - b) = _
    simp only [Pi.sub_apply]
    abel
  have hmem' := (Lp.memLp (T (hmem.toLp _))).ae_eq hae
  have hnorm : normLp 2 μ
      ((fun x => φ i x - volumeMean B (φ i)) - (fun x => φ j x - volumeMean B (φ j))) = ‖T (hmem.toLp (fun x => v x - b))‖ := by
    rw [← norm_toLp_eq hmem']
    congr 1
    apply Lp.ext
    exact hmem'.coeFn_toLp.trans hae.symm
  rw [hnorm, mul_assoc]
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_toLp_eq hmem]
  simpa only [gradVec_sub (hφ i).1 (hφ j).1, v] using hb.2

/-- Convergence on the cap is exactly convergence of its zero extensions on the ball. -/
private theorem tendsto_indicatorLp {F : Type*} [NormedAddCommGroup F]
    {μ ν : Measure (Point d)} {D : Set (Point d)} (hD : MeasurableSet D)
    (hν : μ.restrict D = ν) {u : ℕ → Point d → F} {v : Point d → F}
    (hu : ∀ j, MemLp (u j) 2 ν) (hv : MemLp v 2 ν)
    (ht : Tendsto (fun j => (hu j).toLp (u j)) atTop (𝓝 (hv.toLp v))) :
    Tendsto (fun j => ((memLp_indicator_iff_restrict hD).mpr (hν.symm ▸ hu j)).toLp (D.indicator (u j)))
      atTop (𝓝 (((memLp_indicator_iff_restrict hD).mpr (hν.symm ▸ hv)).toLp (D.indicator v))) := by
  subst ν
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  convert ht using 1
  funext j
  simp only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  rw [← indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hD]

private theorem glue_limits {S : ℕ → Set (Point d)} (hS : ∀ k, MeasurableSet (S k))
    (hmono : Monotone S) {u : ℕ → Field d m}
    (hu : ∀ k j, MemLp (u j) 2 (volume.restrict (S k))) (z : ∀ k, LocalLp (S k) m)
    (hz : ∀ k, Tendsto (fun j => (hu k j).toLp (u j)) atTop (𝓝 (z k))) :
    ∃ v : Field d m, ∀ k, ⇑(z k) =ᵐ[volume.restrict (S k)] v := by
  classical
  have hcoh (k l : ℕ) (hkl : k ≤ l) : ⇑(z l) =ᵐ[volume.restrict (S k)] z k := by
    let h := Measure.restrict_mono (μ := (volume : Measure (Point d))) (hmono hkl) le_rfl
    have ht := ((changeMeasure h).continuous.tendsto (z l)).comp (hz l)
    have heq : changeMeasure h (z l) = z k :=
      tendsto_nhds_unique (by simpa only [Function.comp_def, changeMeasure_toLp] using ht) (hz k)
    rw [← heq]
    exact (changeMeasure_ae h _).symm
  let v : Field d m := fun x => if hx : ∃ k, x ∈ S k then z (Nat.find hx) x else 0
  refine ⟨v, fun k => ?_⟩
  have hcount : ∀ᵐ x ∂volume.restrict (S k), ∀ j, j ≤ k → x ∈ S j → z k x = z j x := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ≤ k
    · rw [ae_restrict_iff' (hS k)]
      have he := (ae_restrict_iff' (hS j)).mp (hcoh j k hj)
      filter_upwards [he] with x hx _ _ hxj
      exact hx hxj
    · exact ae_of_all _ (fun _ h => (hj h).elim)
  filter_upwards [hcount, ae_restrict_mem (hS k)] with x hx hxk
  have he : ∃ j, x ∈ S j := ⟨k, hxk⟩
  simpa only [v, dite_eq_left he] using hx (Nat.find he) (Nat.find_min' he hxk) (Nat.find_spec he)

private theorem ball_subset_exhaustion (p q : Point d) (r : ℝ) :
    ∃ k : ℕ, ball q r ⊆ ball p ((k : ℝ) + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (r + dist q p)
  refine ⟨k, fun x hx => ?_⟩
  have hx' := mem_ball.mp hx
  exact mem_ball.mpr (by linarith [dist_triangle x q p])

private theorem reconstruct_of_anchored {D : Set (Point d)} {bc : BoundaryCondition}
    (hD : IsOpen D) (p : Point d) {u : ℕ → Field d m} {Z : ℕ → FluxField d m}
    {W : FluxField d m}
    (hsmooth : ∀ j, LocalEnergyRepresentative bc D (u j) (Z j))
    (hZ : ∀ j, MemLp (Z j) 2 (volume.restrict D)) (hw : MemLp W 2 (volume.restrict D))
    (hlim : Tendsto (fun j => (hZ j).toLp (Z j)) atTop (𝓝 (hw.toLp W)))
    (hbound : ∀ k : ℕ, ∃ K ≥ 0, ∀ i j,
      normLp 2 (volume.restrict (D ∩ ball p ((k : ℝ) + 1))) (u i - u j) ≤
        K * normLp 2 (volume.restrict (D ∩ ball p ((k : ℝ) + 1))) (Z i - Z j)) :
    ∃ v : Field d m, LocalEnergyRepresentative bc D v W ∧
      ∀ q : Point d, ∀ (r : ℝ) (hr : 0 < r), ∃ (hv : MemLp v 2 (volume.restrict (D ∩ ball q r))),
        Tendsto (fun j => ((hsmooth j q r hr).1.1).toLp (u j)) atTop (𝓝 (hv.toLp v)) := by
  classical
  let S (k : ℕ) := D ∩ ball p ((k : ℝ) + 1)
  have hSm : Monotone S := fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (by
    exact add_le_add_left (Nat.cast_le.mpr h) 1))
  have hu (k j : ℕ) : MemLp (u j) 2 (volume.restrict (S k)) :=
    (hsmooth j p _ (by positivity)).1.1
  have hex (k : ℕ) : ∃ z : LocalLp (S k) m,
      Tendsto (fun j => (hu k j).toLp (u j)) atTop (𝓝 z) := by
    obtain ⟨K, hK, hb⟩ := hbound k
    have hle := Measure.restrict_mono (μ := (volume : Measure (Point d)))
      (inter_subset_left : S k ⊆ D) le_rfl
    have ht := tendsto_restrictLp hle hZ hw hlim
    exact cauchySeq_tendsto_of_complete
      (cauchy_of_gradient_bound (hu k) (fun j => (hZ j).mono_measure hle)
        (Tendsto.cauchySeq ht) hK hb)
  choose z hz using hex
  obtain ⟨v, hv⟩ := glue_limits (fun _ => (hD.inter isOpen_ball).measurableSet) hSm hu z hz
  have hvLp (k : ℕ) := (Lp.memLp (z k)).ae_eq (hv k)
  have ht (k : ℕ) : Tendsto (fun j => (hu k j).toLp (u j)) atTop (𝓝 ((hvLp k).toLp v)) := by
    have he : z k = (hvLp k).toLp v := Lp.ext ((hv k).trans (hvLp k).coeFn_toLp.symm)
    exact he ▸ hz k
  have hlocal (q : Point d) (r : ℝ) (hr : 0 < r) :
      ∃ hv' : MemLp v 2 (volume.restrict (D ∩ ball q r)),
        Tendsto (fun j => ((hsmooth j q r hr).1.1).toLp (u j)) atTop (𝓝 (hv'.toLp v)) := by
    obtain ⟨k, hk⟩ := ball_subset_exhaustion p q r
    have hle := Measure.restrict_mono (μ := (volume : Measure (Point d)))
      (inter_subset_inter_right D hk) le_rfl
    exact ⟨(hvLp k).mono_measure hle, tendsto_restrictLp hle (hu k) (hvLp k) (ht k)⟩
  refine ⟨v, ?_, hlocal⟩
  intro q r hr
  obtain ⟨hv', ht'⟩ := hlocal q r hr
  have hle := Measure.restrict_mono (μ := (volume : Measure (Point d)))
    (inter_subset_left : D ∩ ball q r ⊆ D) le_rfl
  have hgrad := tendsto_restrictLp hle hZ hw hlim
  have hw' := hw.mono_measure hle
  refine ⟨weakGradient_limit (fun j => (hsmooth j q r hr).1) hv' hw' ht' hgrad, ?_⟩
  intro hbc
  have he : ((volume : Measure (Point d)).restrict (ball q r)).restrict D =
      volume.restrict (D ∩ ball q r) := Measure.restrict_restrict hD.measurableSet
  have hv₀ := he.symm ▸ hv'
  have hw₀ := he.symm ▸ hw'
  exact weakGradient_limit (fun j => (hsmooth j q r hr).2 hbc)
    ((memLp_indicator_iff_restrict hD.measurableSet).mpr hv₀)
    ((memLp_indicator_iff_restrict hD.measurableSet).mpr hw₀)
    (tendsto_indicatorLp hD.measurableSet he (fun j => (hsmooth j q r hr).1.1) hv' ht')
    (tendsto_indicatorLp hD.measurableSet he (fun j => (hZ j).mono_measure hle) hw' hgrad)

private theorem anchored_approx
    (hP : ConvexMeanPoincare.Stmt) (hP₀ : CapZeroPoincare.Stmt)
    (hSmooth : SmoothLocalEnergy.Stmt) {Ω : Domain d} {D : Set (Point d)}
    {n : Point d → Point d} {bc : BoundaryCondition}
    (hd : 2 ≤ d) (hclass : InDomainClass Ω D n) (hD : IsOpen D)
    (hne : D.Nonempty) (hconv : Convex ℝ D)
    (hface : bc = .dirichlet → (frontier D).Nonempty)
    {W : FluxField d m} (hW : EnergyGradient bc D W) :
    ∃ (φ : ℕ → Field d m) (hφ : ∀ j, MemLp (gradVec (φ j)) 2 (volume.restrict D))
      (hw : MemLp W 2 (volume.restrict D)) (c : ℕ → Value m) (v : Field d m),
      (∀ j, EnergyTest bc D (φ j)) ∧
      Tendsto (fun j => (hφ j).toLp (gradVec (φ j))) atTop (𝓝 (hw.toLp W)) ∧
      (bc = .dirichlet → c = 0) ∧ LocalEnergyRepresentative bc D v W ∧
      ∀ q : Point d, ∀ (r : ℝ), 0 < r →
        ∃ (hu : ∀ j, MemLp (fun x => φ j x - c j) 2 (volume.restrict (D ∩ ball q r)))
          (hv : MemLp v 2 (volume.restrict (D ∩ ball q r))),
          Tendsto (fun j => (hu j).toLp (fun x => φ j x - c j)) atTop (𝓝 (hv.toLp v)) := by
  obtain ⟨φ, hφ, hw, htest, ht⟩ := energy_approx hW
  have hanchor : ∃ (p : Point d) (c : ℕ → Value m), (bc = .dirichlet → c = 0) ∧
      ∀ k : ℕ, ∃ K ≥ 0, ∀ i j,
        normLp 2 (volume.restrict (D ∩ ball p ((k : ℝ) + 1)))
          ((fun x => φ i x - c i) - (fun x => φ j x - c j)) ≤
        K * normLp 2 (volume.restrict (D ∩ ball p ((k : ℝ) + 1)))
          (gradVec (φ i) - gradVec (φ j)) := by
    cases bc with
    | dirichlet =>
      obtain ⟨p, hp⟩ := hface rfl
      refine ⟨p, 0, fun _ => rfl, fun k => ?_⟩
      simpa using dirichlet_cap_bound hP₀ hd hD hclass hp
        (by positivity : 0 < (k : ℝ) + 1) φ htest
    | conormal =>
      obtain ⟨p, hp⟩ := hne
      let B := D ∩ ball p 1
      have hB : B.Nonempty := ⟨p, hp, mem_ball_self zero_lt_one⟩
      have hB0 : volume B ≠ 0 := ((hD.inter isOpen_ball).measure_pos volume hB).ne'
      have hBt : volume B ≠ ⊤ := (isBounded_ball.subset inter_subset_right).measure_lt_top.ne
      refine ⟨p, fun j => volumeMean B (φ j), by simp, fun k => ?_⟩
      exact conormal_cap_bound hP hd hD hconv hB0 hBt
        (by positivity : 0 < (k : ℝ) + 1)
        (inter_subset_inter_right D (ball_subset_ball (by simp))) φ htest
  obtain ⟨p, c, hc, hb⟩ := hanchor
  let u (j : ℕ) : Field d m := fun x => φ j x - c j
  have hloc (j : ℕ) : LocalEnergyRepresentative bc D (u j) (gradVec (φ j)) := by
    rw [← gradVec_sub_const (htest j).1 (c j)]
    apply hSmooth Ω D n hd hclass bc (u j)
      (smoothNear_global ((htest j).1.sub contDiff_const))
    intro he
    simpa [u, hc he] using test_zero_frontier hD (he ▸ htest j)
  obtain ⟨v, hv, hlim⟩ := reconstruct_of_anchored hD p hloc hφ hw ht hb
  refine ⟨φ, hφ, hw, c, v, htest, ht, hc, hv, fun q r hr => ?_⟩
  obtain ⟨hv', ht'⟩ := hlim q r hr
  exact ⟨fun j => (hloc j q r hr).1.1, hv', ht'⟩

public theorem EnergyReconstruct.of_inputs (hP : ConvexMeanPoincare.Stmt)
    (hP₀ : CapZeroPoincare.Stmt) (hSmooth : SmoothLocalEnergy.Stmt) :
    EnergyReconstruct.Stmt := by
  intro d m Ω D n bc hd hclass hproper W hW
  obtain ⟨hD, hne, hconv, hfront, _, _⟩ := DomainClassBasic.proof Ω D n hd hclass
  obtain ⟨_, _, _, _, v, _, _, _, hv, _⟩ :=
    anchored_approx hP hP₀ hSmooth hd hclass hD hne hconv (fun h => hfront (hproper h)) hW
  exact ⟨v, hv⟩

private theorem coeff_action_memLp {D : Set (Point d)} {A : Coeff d m} {M : ℝ}
    (hD : IsOpen D) (hs : SmoothCoeffNear (closure D) A)
    (hb : ScaledCoeffBound 0 1 D M A) {W : FluxField d m}
    (hw : MemLp W 2 (volume.restrict D)) :
    MemLp (actOnGradient A W) 2 (volume.restrict D) := by
  let μ := (volume : Measure (Point d)).restrict D
  have hentry (i j : Fin d) (α β : Fin m) :
      MemLp (fun x => A x i j α β * W x (j, β)) 2 μ := by
    obtain ⟨U, _, hU, hreg⟩ := hs i j α β
    have ha : AEMeasurable (fun x => A x i j α β) μ :=
      aemeasurable_restrict_of_measurable_subtype hD.measurableSet
        (hreg.continuousOn.mono (subset_closure.trans hU)).domRestrict.measurable
    have hw' : AEMeasurable (fun x => W x (j, β)) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (j, β)).continuous.measurable.comp_aemeasurable
        hw.aemeasurable
    apply hw.of_le_mul ((ha.mul hw').aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hA : ‖A x i j α β‖ ≤ M := by simpa using hb i j α β 0 le_rfl x hx
    change ‖A x i j α β * W x (j, β)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hA.trans (le_abs_self M)) (PiLp.norm_apply_le (W x) (j, β))
      (norm_nonneg _) (abs_nonneg _)
  let b := EuclideanSpace.basisFun (Fin d × Fin m) ℝ
  have he : ∀ x, actOnGradient A W x = ∑ p,
      (∑ j, ∑ β, A x p.1 j p.2 β * W x (j, β)) • b p :=
    fun x => (b.sum_repr (actOnGradient A W x)).symm
  simp only [funext he]
  apply memLp_finsetSum
  intro p _
  have hsum := memLp_finsetSum Finset.univ (fun j _ =>
    memLp_finsetSum Finset.univ (fun β _ => hentry p.1 j p.2 β))
  exact hsum.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (b p))

private theorem source_cap_memLp {D : Set (Point d)} {p : Point d} {r : ℝ}
    (hD : IsOpen D) {f : Field d m} (hf : SmoothNear (closure D) f) :
    MemLp f 2 (volume.restrict (D ∩ ball p r)) := by
  let S := D ∩ ball p r
  let μ := (volume : Measure (Point d)).restrict S
  obtain ⟨U, _, hU, hreg⟩ := hf
  have hB : Bornology.IsBounded S := isBounded_ball.subset inter_subset_right
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hcont : ContinuousOn f (closure S) :=
    hreg.continuousOn.mono ((closure_mono inter_subset_left).trans hU)
  obtain ⟨C, hC⟩ := hB.isCompact_closure.bddAbove_image hcont.norm
  have hm : AEStronglyMeasurable f μ :=
    (aemeasurable_restrict_of_measurable_subtype (hD.inter isOpen_ball).measurableSet
      (hcont.mono subset_closure).domRestrict.measurable).aestronglyMeasurable
  apply (memLp_const (p := 2) (μ := μ) (1 : ℝ)).of_le_mul hm
  filter_upwards [ae_restrict_mem (hD.inter isOpen_ball).measurableSet] with x hx
  simpa using hC (mem_image_of_mem (fun y => ‖f y‖) (subset_closure hx))

private theorem cap_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Point d)} (hD : IsOpen D) {p : Point d} {r : ℝ}
    {g : Point d → F} (hzero : EqOn g 0 (D \ ball p r)) :
    (Integrable g (volume.restrict (D ∩ ball p r)) →
      Integrable g (volume.restrict D)) ∧
      (∫ x in D, g x) = ∫ x in D ∩ ball p r, g x := by
  have he : ((volume : Measure (Point d)).restrict D).restrict (ball p r) =
      volume.restrict (D ∩ ball p r) := by
    rw [Measure.restrict_restrict measurableSet_ball, inter_comm]
  have hae : (ball p r).indicator g =ᵐ[volume.restrict D] g := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    by_cases hb : x ∈ ball p r
    · exact indicator_of_mem hb g
    · rw [indicator_of_notMem hb, hzero ⟨hx, hb⟩, Pi.zero_apply]
  constructor
  · intro h
    have hi : IntegrableOn g (ball p r) (volume.restrict D) := by
      unfold IntegrableOn
      rwa [he]
    exact ((integrable_indicator_iff measurableSet_ball).mpr hi).congr hae
  · rw [← integral_congr_ae hae, integral_indicator measurableSet_ball, he]

private theorem inner_sub_const_integral {μ : Measure (Point d)}
    {f v : Field d m} (hf : Integrable f μ) (hv : Integrable (fun x => inner ℝ (f x) (v x)) μ)
    {c : Value m} (hc : inner ℝ (∫ x, f x ∂μ) c = 0) :
    (∫ x, inner ℝ (f x) (v x - c) ∂μ) = ∫ x, inner ℝ (f x) (v x) ∂μ := by
  let L := (innerSL ℝ (E := Value m)).flip c
  have hL : Integrable (fun x => inner ℝ (f x) c) μ := L.integrable_comp hf
  have hI : (∫ x, inner ℝ (f x) c ∂μ) = 0 := (L.integral_comp_comm hf).trans hc
  simp_rw [inner_sub_right, integral_sub hv hL, hI, sub_zero]

private theorem weak_sub_same {S : Set (Point d)} {u v : Field d m} {V : FluxField d m}
    (hu : HasWeakGradientOn S u V) (hv : HasWeakGradientOn S v V) :
    HasWeakGradientOn S (u - v) 0 := by
  refine ⟨hu.1.sub hv.1, MemLp.zero, ?_⟩
  intro i ψ hψ
  obtain ⟨hui, _, hue⟩ := hu.2.2 i ψ hψ
  obtain ⟨hvi, _, hve⟩ := hv.2.2 i ψ hψ
  have hrow : fluxRow (0 : FluxField d m) i = 0 := rfl
  simp only [Pi.sub_apply, inner_sub_left, hrow, Pi.zero_apply, inner_zero_left,
    integral_zero, neg_zero]
  exact ⟨hui.sub hvi, integrable_zero _ _ _, by rw [integral_sub hui hvi, hue, hve, sub_self]⟩

private theorem exterior_cap_positive {D : Set (Point d)} {p ν : Point d} {r : ℝ}
    (hr : 0 < r) (hn : ‖ν‖ = 1) (hs : D ⊆ halfSpace ν (inner ℝ p ν)) :
    ∃ E : Set (Point d), IsOpen E ∧ E.Nonempty ∧ E ⊆ ball p r \ D := by
  let E := ball p r ∩ {x | inner ℝ p ν < inner ℝ x ν}
  have hE : IsOpen E :=
    isOpen_ball.inter (isOpen_lt continuous_const ((innerSL ℝ (E := Point d)).flip ν).continuous)
  refine ⟨E, hE, ?_, fun x hx => ⟨hx.1, fun h => ?_⟩⟩
  · refine ⟨p + (r / 2) • ν, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hn, mul_one]
      linarith
    · change inner ℝ p ν < inner ℝ (p + (r / 2) • ν) ν
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
      linarith
  · have hlt : inner ℝ x ν < inner ℝ p ν := hs h
    have hgt : inner ℝ p ν < inner ℝ x ν := hx.2
    exact (lt_asymm hlt) hgt

private theorem dirichlet_reps_ae_eq {D : Set (Point d)} (hD : IsOpen D)
    {p ν : Point d} {r : ℝ} (hr : 0 < r) (hn : ‖ν‖ = 1)
    (hs : D ⊆ halfSpace ν (inner ℝ p ν))
    {u v : Field d m} {V : FluxField d m}
    (hu : HasWeakGradientOn (ball p r) (D.indicator u) (D.indicator V))
    (hv : HasWeakGradientOn (ball p r) (D.indicator v) (D.indicator V)) :
    u =ᵐ[volume.restrict (D ∩ ball p r)] v := by
  obtain ⟨c, hc⟩ := weakGradientZero_ae_const isOpen_ball (convex_ball p r)
    ⟨p, mem_ball_self hr⟩ isBounded_ball (weak_sub_same hu hv)
  obtain ⟨E, hE, hne, hsub⟩ := exterior_cap_positive hr hn hs
  have hEc := ae_restrict_of_ae_restrict_of_subset (μ := (volume : Measure (Point d)))
    (hsub.trans sdiff_subset) hc
  have hz : ∀ᵐ x ∂volume.restrict E, (0 : Value m) = c := by
    filter_upwards [hEc, ae_restrict_mem hE.measurableSet] with x hcx hx
    have hnot := (hsub hx).2
    simpa [hnot] using hcx
  have hpos := hE.measure_pos (volume : Measure (Point d)) hne
  have : NeZero ((volume : Measure (Point d)).restrict E) :=
    ⟨fun h => hpos.ne' (by simpa using congrArg (fun μ : Measure (Point d) => μ univ) h)⟩
  obtain ⟨_, hcz⟩ := hz.exists
  have hcap := ae_restrict_of_ae_restrict_of_subset (μ := (volume : Measure (Point d)))
    (inter_subset_right : D ∩ ball p r ⊆ ball p r) hc
  filter_upwards [hcap, ae_restrict_mem (hD.inter isOpen_ball).measurableSet] with x hcx hx
  exact sub_eq_zero.mp (by simpa [hx.1, ← hcz] using hcx)

/-- Extend the compact-test identity in SLN L581–591 by local convergence of
the potentials and global convergence of their gradients. -/
public theorem EnergyTestVolume.of_inputs (hP : ConvexMeanPoincare.Stmt)
    (hP₀ : CapZeroPoincare.Stmt) (hSmooth : SmoothLocalEnergy.Stmt) :
    EnergyTestVolume.Stmt := by
  intro d m Ω D n hd hclass bc p r M A hp hface hr hs hb f v G W V hf hf0 hmean hG hEq hV hv
  obtain ⟨hD, hne, hconv, _, hnormal, _⟩ := DomainClassBasic.proof Ω D n hd hclass
  obtain ⟨φ, hφ, hVL, c, z, htest, ht, hc, hz, hloc⟩ :=
    anchored_approx hP hP₀ hSmooth hd hclass hD hne hconv (fun h => ⟨p, hface h⟩) hV
  obtain ⟨huL, hzL, htL⟩ := hloc p r hr
  let S := D ∩ ball p r
  let μ := (volume : Measure (Point d)).restrict S
  let u (j : ℕ) : Field d m := fun x => φ j x - c j
  have hS : IsOpen S := hD.inter isOpen_ball
  have hSB : Bornology.IsBounded S := isBounded_ball.subset inter_subset_right
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hSB.measure_lt_top.ne
  have hfL : MemLp f 2 μ := source_cap_memLp hD hf
  have hfI : Integrable f μ := hfL.integrable (by norm_num)
  have hcancel (h : bc = .conormal) : (∫ x in S, f x) = 0 :=
    (cap_integral hD hf0).2.symm.trans (hmean h)
  have hdots (g : Field d m) (hg : MemLp g 2 μ) :
      Integrable (fun x => inner ℝ (f x) (g x)) (volume.restrict D) ∧
        (∫ x in D, inner ℝ (f x) (g x)) = ∫ x in S, inner ℝ (f x) (g x) := by
    have hzero : EqOn (fun x => inner ℝ (f x) (g x)) 0 (D \ ball p r) :=
      fun x hx => by simp [show f x = 0 from hf0 hx]
    exact ⟨(cap_integral hD hzero).1 (inner_toLp hfL hg).1, (cap_integral hD hzero).2⟩
  have hvL : MemLp v 2 μ := (hv p r hr).1.1
  have hcompare : (∫ x in S, inner ℝ (f x) (z x)) = ∫ x in S, inner ℝ (f x) (v x) := by
    cases bc with
    | dirichlet =>
      obtain ⟨hn, hsupport⟩ := hnormal p (hface rfl)
      have he := dirichlet_reps_ae_eq hD hr hn hsupport ((hz p r hr).2 rfl) ((hv p r hr).2 rfl)
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    | conormal =>
      have hSn : S.Nonempty := by
        obtain ⟨x, hxD, hxB⟩ := Metric.mem_closure_iff.mp hp r hr
        exact ⟨x, hxD, mem_ball.mpr (by simpa [dist_comm] using hxB)⟩
      obtain ⟨a, ha⟩ := weakGradientZero_ae_const hS (hconv.inter (convex_ball _ _)) hSn hSB
        (weak_sub_same (hz p r hr).1 (hv p r hr).1)
      have he : (fun x => z x - a) =ᵐ[μ] v := by
        filter_upwards [ha] with x hx
        exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp hx |>.trans (add_comm _ _))
      have hshift := inner_sub_const_integral hfI (inner_toLp hfL hzL).1
        (c := a) (by simp [μ, hcancel rfl])
      refine hshift.symm.trans (integral_congr_ae ?_)
      filter_upwards [he] with x hx
      rw [hx]
  have hsub (j : ℕ) : (∫ x in S, inner ℝ (f x) (u j x)) =
      ∫ x in D, inner ℝ (f x) (φ j x) := by
    have hφL : MemLp (φ j) 2 μ :=
      (htest j).1.continuous.memLp_of_hasCompactSupport (htest j).2.1
    have hcancel' : inner ℝ (∫ x, f x ∂μ) (c j) = 0 := by
      cases bc with
      | dirichlet => simp [hc rfl]
      | conormal => simp [μ, hcancel rfl]
    exact (inner_sub_const_integral hfI (inner_toLp hfL hφL).1 hcancel').trans
      (hdots (φ j) hφL).2.symm
  have hscalar : Tendsto (fun j => ∫ x in D, inner ℝ (f x) (φ j x)) atTop
      (𝓝 (∫ x in D, inner ℝ (f x) (v x))) := by
    have h := (tendsto_const_nhds (x := hfL.toLp f)).inner (𝕜 := ℝ) htL
    simp_rw [(inner_toLp hfL (huL _)).2] at h
    rw [(inner_toLp hfL hzL).2, hcompare, ← (hdots v hvL).2] at h
    exact h.congr hsub
  obtain ⟨hWL, _⟩ := hEq.1
  have hAW := coeff_action_memLp hD hs hb hWL
  have hA_lim : Tendsto (fun j => ∫ x in D, gradientPair A W (gradVec (φ j)) x) atTop
      (𝓝 (∫ x in D, gradientPair A W V x)) := by
    have h := (tendsto_const_nhds (x := hAW.toLp _)).inner (𝕜 := ℝ) ht
    simpa only [(inner_toLp hAW (hφ _)).2, (inner_toLp hAW hVL).2, gradientPair] using h
  have hG_lim : Tendsto (fun j => ∫ x in D, inner ℝ (G x) (gradVec (φ j) x)) atTop
      (𝓝 (∫ x in D, inner ℝ (G x) (V x))) := by
    have h := (tendsto_const_nhds (x := hG.toLp G)).inner (𝕜 := ℝ) ht
    simpa only [(inner_toLp hG (hφ _)).2, (inner_toLp hG hVL).2] using h
  refine ⟨(inner_toLp hAW hVL).1, (hdots v hvL).1, (inner_toLp hG hVL).1, ?_⟩
  exact tendsto_nhds_unique hA_lim ((hscalar.add hG_lim).congr
    (fun j => (hEq.2 (φ j) (htest j)).2.symm))

end BoundaryLayers
