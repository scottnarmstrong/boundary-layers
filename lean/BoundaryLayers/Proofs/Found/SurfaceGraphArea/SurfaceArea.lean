/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Surface
public import BoundaryLayers.Statements.Found.Class
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Graph area in the Hausdorff normalization of AKMP L365–373. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Pointwise Topology

noncomputable section

namespace BoundaryLayers

private theorem range_orthogonal {k d : ℕ} {E : Point k →ₗᵢ[ℝ] Point d} {ν : Point d}
    (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0}) (w : Point k) :
    inner ℝ (E w) ν = 0 := by
  have hw : E w ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨w, rfl⟩
  rw [hE] at hw
  exact hw

private def tangentGraph {k d : ℕ} (E : Point k →ₗᵢ[ℝ] Point d) (ν : Point d)
    (L : Point k →L[ℝ] ℝ) : Point k →ₗ[ℝ] Point d :=
  E.toLinearMap - L.toLinearMap.smulRight ν

private theorem tangentGraph_inner {k d : ℕ} (E : Point k →ₗᵢ[ℝ] Point d) (ν : Point d)
    (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0) (L : Point k →L[ℝ] ℝ)
    (x y : Point k) :
    inner ℝ (tangentGraph E ν L x) (tangentGraph E ν L y) =
      inner ℝ x y + L x * L y := by
  have hνE : ∀ z, inner ℝ ν (E z) = 0 := fun z => (real_inner_comm _ _).trans (hE z)
  change inner ℝ (E x - L x • ν) (E y - L y • ν) = _
  simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hE, hνE, hν, E.inner_map_map, mul_comm]

private theorem tangentGraph_area {k d : ℕ} (E : Point k →ₗᵢ[ℝ] Point d) (ν : Point d)
    (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0) (L : Point k →L[ℝ] ℝ)
    (s : Set (Point k)) :
    (μHE[k] : Measure (Point d)) (tangentGraph E ν L '' s) =
      ENNReal.ofReal (Real.sqrt (1 + ‖L‖ ^ 2)) * volume s := by
  let T := tangentGraph E ν L
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let u : Fin k → ℝ := fun i => L (b i)
  -- The Gram matrix is the identity plus an outer product.
  have hg : Matrix.gram ℝ (T ∘ b) = 1 + Matrix.vecMulVec u u := by
    ext i j
    rw [Matrix.gram, Matrix.of_apply, Function.comp_apply, Function.comp_apply,
      tangentGraph_inner E ν hν hE, Matrix.add_apply, Matrix.vecMulVec_apply]
    simp [u, b.inner_eq_ite, Matrix.one_apply]
  have hsq : T.normDet ^ 2 = 1 + ‖L‖ ^ 2 := by
    have hs := T.normDet_sq_eq_det_gram b
    change T.normDet ^ 2 = (Matrix.gram ℝ (T ∘ b)).det at hs
    rw [hs, hg,
      Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    have ha := b.sum_sq_inner_left ((InnerProductSpace.toDual ℝ (Point k)).symm L)
    simpa [dotProduct, u, pow_two, InnerProductSpace.toDual_symm_apply] using ha
  have hdet : T.normDet = Real.sqrt (1 + ‖L‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq T.normDet_nonneg]
  simpa [T, hdet] using T.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s

private theorem hausdorff_image_le {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {s : Set X} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (k : ℕ) :
    (μHE[k] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ k * (μHE[k] : Measure X) s := by
  have h := hf.hausdorffMeasure_image_le (d := (k : ℝ)) (Nat.cast_nonneg k)
  rw [ENNReal.rpow_natCast] at h
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  exact (mul_le_mul_right h _).trans_eq (mul_left_comm _ _ _)

private theorem measure_image_compare {X Y Z : Type*} [Nonempty X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : X → Y} {g : X → Z} {s : Set X} (hf : InjOn f s) {K : ℝ≥0} (k : ℕ)
    (hle : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    (μHE[k] : Measure Z) (g '' s) ≤ (K : ℝ≥0∞) ^ k * (μHE[k] : Measure Y) (f '' s) := by
  have hLip : LipschitzOnWith K (g ∘ f.invFunOn s) (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, hf.leftInvOn_invFunOn hx, hf.leftInvOn_invFunOn hy]
      using hle x hx y hy
  simpa only [image_comp, hf.invFunOn_image Subset.rfl] using hausdorff_image_le hLip k

private def graph {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (h : Point k → ℝ) (z : Point k) : Point d :=
  p + E z - h z • ν

private theorem norm_coordinate_sq {k d : ℕ} (E : Point k →ₗᵢ[ℝ] Point d) (ν : Point d)
    (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0) (z : Point k) (t : ℝ) :
    ‖E z - t • ν‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
  have orth : inner ℝ (E z) (-t • ν) = 0 := by simp [real_inner_smul_right, hE]
  rw [sub_eq_add_neg, ← neg_smul, norm_add_sq_real, orth, mul_zero, add_zero,
    E.norm_map, norm_smul, hν, mul_one, norm_neg, Real.norm_eq_abs, sq_abs]

private theorem graph_sub {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (h : Point k → ℝ) (x y : Point k) :
    graph p ν E h x - graph p ν E h y = E (x - y) - (h x - h y) • ν := by
  simp only [graph, map_sub, sub_smul]
  abel

private theorem graph_dist_sq {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0) (h : Point k → ℝ)
    (x y : Point k) :
    dist (graph p ν E h x) (graph p ν E h y) ^ 2 = dist x y ^ 2 + (h x - h y) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [graph_sub, norm_coordinate_sq E ν hν hE]

private theorem graph_antilipschitz {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0) (h : Point k → ℝ) :
    AntilipschitzWith 1 (graph p ν E h) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simp only [NNReal.coe_one, one_mul]
  nlinarith [graph_dist_sq p ν E hν hE h x y, sq_nonneg (h x - h y),
    dist_nonneg (x := x) (y := y), dist_nonneg (x := graph p ν E h x) (y := graph p ν E h y)]

private theorem graph_continuous {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    {h : Point k → ℝ} (hh : Continuous h) : Continuous (graph p ν E h) :=
  (continuous_const.add E.continuous).sub (hh.smul continuous_const)

private theorem graph_dist_compare {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0) {h g : Point k → ℝ}
    {s : Set (Point k)} {e : ℝ≥0}
    (he : LipschitzOnWith e (fun z => h z - g z) s) {x y : Point k} (hx : x ∈ s) (hy : y ∈ s) :
    dist (graph p ν E h x) (graph p ν E h y) ≤
      ((1 + e : ℝ≥0) : ℝ) * dist (graph p ν E g x) (graph p ν E g y) := by
  have hbase : dist x y ≤ dist (graph p ν E g x) (graph p ν E g y) := by
    simpa only [NNReal.coe_one, one_mul] using
      (graph_antilipschitz p ν E hν hE g).le_mul_dist x y
  have he' : |(h x - h y) - (g x - g y)| ≤ (e : ℝ) * dist x y := by
    rw [show (h x - h y) - (g x - g y) = (h x - g x) - (h y - g y) by ring]
    exact he.dist_le_mul x hx y hy
  let a : ℝ := h x - h y
  let b : ℝ := g x - g y
  let u : Point d := E (x - y)
  have hdelta : u - a • ν = (b - a) • ν + (u - b • ν) := by
    rw [sub_smul b a ν]
    abel
  have herr : ‖(b - a) • ν‖ ≤ (e : ℝ) * dist x y := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_sub_comm]
    exact he'
  have hg : dist (graph p ν E g x) (graph p ν E g y) = ‖u - b • ν‖ := by
    rw [dist_eq_norm, graph_sub]
  rw [dist_eq_norm (graph p ν E h x), graph_sub, hg, NNReal.coe_add, NNReal.coe_one]
  change ‖u - a • ν‖ ≤ (1 + (e : ℝ)) * ‖u - b • ν‖
  calc
    ‖u - a • ν‖ ≤ ‖(b - a) • ν‖ + ‖u - b • ν‖ := by
      rw [hdelta]
      exact norm_add_le _ _
    _ ≤ (e : ℝ) * ‖u - b • ν‖ + ‖u - b • ν‖ :=
      add_le_add_left (herr.trans (mul_le_mul_of_nonneg_left (hg ▸ hbase) e.coe_nonneg)) _
    _ = _ := by rw [add_mul, one_mul, add_comm]

private def graphJac {k : ℕ} (h : Point k → ℝ) (z : Point k) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2)

private theorem graphJac_continuous {k : ℕ} {h : Point k → ℝ} (hh : ContDiff ℝ ∞ h) :
    Continuous (graphJac h) :=
  Real.continuous_sqrt.comp (continuous_const.add ((hh.continuous_fderiv (by simp)).norm.pow 2))

private theorem one_le_graphJac {k : ℕ} (h : Point k → ℝ) (z : Point k) : 1 ≤ graphJac h z := by
  have hsq : (graphJac h z) ^ 2 = 1 + ‖fderiv ℝ h z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ graphJac h z := Real.sqrt_nonneg _
  nlinarith [sq_nonneg ‖fderiv ℝ h z‖]

private theorem density_patch_bounds {k : ℕ} {j : Point k → ℝ} (hj : Continuous j)
    (hj₁ : ∀ x, 1 ≤ j x) {s : Set (Point k)} (hs : MeasurableSet s) (x : Point k)
    (e : ℝ≥0) (he : ∀ y ∈ s, |j y - j x| ≤ e) :
    let μ := (volume : Measure (Point k)).withDensity (fun y => ENNReal.ofReal (j y))
    let c := ENNReal.ofReal (j x) * volume s
    μ s ≤ ((1 + e : ℝ≥0) : ℝ≥0∞) * c ∧ c ≤ ((1 + e : ℝ≥0) : ℝ≥0∞) * μ s := by
  let K : ℝ≥0 := 1 + e
  have hreal (y) (hy : y ∈ s) : j y ≤ (K : ℝ) * j x ∧ j x ≤ (K : ℝ) * j y := by
    have h := abs_le.mp (he y hy)
    change -(e : ℝ) ≤ j y - j x ∧ j y - j x ≤ e at h
    simp only [K, NNReal.coe_add, NNReal.coe_one]
    constructor <;> nlinarith [hj₁ y, hj₁ x, e.coe_nonneg]
  have hcast (a b : ℝ) (hab : a ≤ (K : ℝ) * b) :
      ENNReal.ofReal a ≤ (K : ℝ≥0∞) * ENNReal.ofReal b := by
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal hab
  change _ ≤ (K : ℝ≥0∞) * _ ∧ _ ≤ (K : ℝ≥0∞) * _
  rw [withDensity_apply _ hs]
  constructor
  · rw [← mul_assoc, ← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_mem hs).mono fun y hy => hcast _ _ (hreal y hy).1)
  · rw [← setLIntegral_const, ← lintegral_const_mul _ hj.measurable.ennreal_ofReal]
    exact lintegral_mono_ae ((ae_restrict_mem hs).mono fun y hy => hcast _ _ (hreal y hy).2)

private theorem graph_patch_bounds {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0) {h : Point k → ℝ}
    (hh : ContDiff ℝ ∞ h) (x : Point k) {v : Set (Point k)} (hv : Convex ℝ v)
    (e : ℝ≥0) (hder : ∀ y ∈ v, ‖fderiv ℝ h y - fderiv ℝ h x‖ ≤ e)
    (hJac : ∀ y ∈ v, |graphJac h y - graphJac h x| ≤ e)
    {s : Set (Point k)} (hs : MeasurableSet s) (hsv : s ⊆ v) :
    let μ := (volume : Measure (Point k)).withDensity (fun z => ENNReal.ofReal (graphJac h z))
    let H := (μHE[k] : Measure (Point d)) (graph p ν E h '' s)
    let K := ((1 + e : ℝ≥0) : ℝ≥0∞) ^ (k + 1)
    H ≤ K * μ s ∧ μ s ≤ K * H := by
  let L := fderiv ℝ h x
  let K : ℝ≥0 := 1 + e
  have hdiff : ∀ y ∈ v, HasFDerivWithinAt (fun z => h z - L z) (fderiv ℝ h y - L) v y :=
    fun y _ => (((hh.differentiable (by simp) y).hasFDerivAt).sub L.hasFDerivAt).hasFDerivWithinAt
  have hLip : LipschitzOnWith e (fun z => h z - L z) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simp only [dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hder hv (hsv hw) (hsv hz)
  have hLip' : LipschitzOnWith e (fun z => L z - h z) s := by
    have heq : (-(fun z => h z - L z)) = (fun z => L z - h z) :=
      funext fun z => neg_sub _ _
    rw [← heq]
    exact hLip.neg
  have h₁ := measure_image_compare (K := K)
    (graph_antilipschitz p ν E hν hE L).injective.injOn k
    (fun z hz w hw => graph_dist_compare p ν E hν hE hLip hz hw)
  have h₂ := measure_image_compare (K := K)
    (graph_antilipschitz p ν E hν hE h).injective.injOn k
    (fun z hz w hw => graph_dist_compare p ν E hν hE hLip' hz hw)
  have hlin : (μHE[k] : Measure (Point d)) (graph p ν E L '' s) =
      ENNReal.ofReal (graphJac h x) * volume s := by
    have hgraph : graph p ν E L = (fun z => p + z) ∘ tangentGraph E ν L := by
      funext z
      change p + E z - L z • ν = p + (E z - L z • ν)
      abel
    rw [hgraph, image_comp, (isometry_add_left p).euclideanHausdorffMeasure_image,
      tangentGraph_area E ν hν hE]
    rfl
  rw [hlin] at h₁ h₂
  obtain ⟨hd₁, hd₂⟩ := density_patch_bounds (graphJac_continuous hh) (one_le_graphJac h)
    hs x e (fun y hy => hJac y (hsv hy))
  dsimp only
  rw [pow_succ]
  constructor
  · refine h₁.trans ?_
    rw [mul_assoc]
    gcongr
  · refine hd₁.trans ?_
    rw [mul_comm ((K : ℝ≥0∞) ^ k) (K : ℝ≥0∞), mul_assoc]
    gcongr

private def tangentCoordinate {k d : ℕ} (p : Point d)
    (E : Point k →ₗᵢ[ℝ] Point d) (x : Point d) : Point k :=
  E.toContinuousLinearMap.adjoint (x - p)

private theorem tangentCoordinate_continuous {k d : ℕ} (p : Point d)
    (E : Point k →ₗᵢ[ℝ] Point d) : Continuous (tangentCoordinate p E) :=
  E.toContinuousLinearMap.adjoint.continuous.comp (continuous_id.sub continuous_const)

private theorem coordinate_graph {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hE : ∀ z, inner ℝ (E z) ν = 0) (h : Point k → ℝ) :
    Function.LeftInverse (tangentCoordinate p E) (graph p ν E h) := by
  let A := E.toContinuousLinearMap.adjoint
  have hA : A ν = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_zero_left]
    exact (E.toContinuousLinearMap.adjoint_inner_left v ν).trans
      ((real_inner_comm _ _).trans (hE v))
  intro z
  have he : A (E z) = z := congrFun (congrArg DFunLike.coe E.adjoint_comp_self) z
  have hsub : graph p ν E h z - p = E z - h z • ν := by
    simp only [graph]
    abel
  change A (graph p ν E h z - p) = z
  rw [hsub, map_sub, map_smul, hA, smul_zero, sub_zero, he]

private theorem graph_subset_frontier {d : ℕ} {D : Set (Point d)} {p ν : Point d}
    {ρ : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hρ : 0 < ρ) (hg : BoundaryGraph D p ν ρ E h) :
    graph p ν E h '' Metric.ball 0 ρ ⊆ frontier D := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' := abs_lt.mp (hg.2.2.2.2.2.1 z hz)
  have ht : h z ∈ Ioo (-ρ) ρ := ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  let v : ℝ → Point d := fun t => p + E z - t • ν
  have hvc : Continuous v := continuous_const.sub (continuous_id.smul continuous_const)
  have hvD : v '' Ioo (h z) ρ ⊆ D := by
    rintro _ ⟨t, htz, rfl⟩
    exact (hg.2.2.2.2.2.2 z hz t ⟨ht.1.trans htz.1, htz.2⟩).2 htz.1
  have hzc : h z ∈ closure (Ioo (h z) ρ) := by
    rw [closure_Ioo ht.2.ne]
    exact ⟨le_rfl, ht.2.le⟩
  refine ⟨closure_mono hvD (image_closure_subset_closure_image hvc ⟨h z, hzc, rfl⟩), ?_⟩
  intro hzD
  exact lt_irrefl _ ((hg.2.2.2.2.2.2 z hz (h z) ht).1 (interior_subset hzD))

private theorem graph_measure_compare {k d : ℕ} (p ν : Point d)
    (E : Point k →ₗᵢ[ℝ] Point d) (hν : ‖ν‖ = 1) (hE : ∀ z, inner ℝ (E z) ν = 0)
    {h : Point k → ℝ} (hh : ContDiff ℝ ∞ h)
    (emb : MeasurableEmbedding (graph p ν E h)) (s : Set (Point k)) (hs : MeasurableSet s) :
    (μHE[k] : Measure (Point d)) (graph p ν E h '' s) =
      ((volume : Measure (Point k)).withDensity (fun z => ENNReal.ofReal (graphJac h z))) s := by
  let H := (μHE[k] : Measure (Point d)).comap (graph p ν E h)
  let μ := (volume : Measure (Point k)).withDensity (fun z => ENNReal.ofReal (graphJac h z))
  rw [← emb.comap_apply]
  change H s = μ s
  have hcompare (e : ℝ≥0) (he : 0 < e) :
      H s ≤ ((1 + e : ℝ≥0) : ℝ≥0∞) ^ (k + 1) * μ s ∧
      μ s ≤ ((1 + e : ℝ≥0) : ℝ≥0∞) ^ (k + 1) * H s := by
    have he' : 0 < (e : ℝ) := he
    -- The coordinate sup norm gives open cubes in Euclidean parameter space.
    let P := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
    let cube (x : Point k) (r : ℝ) := P ⁻¹' Metric.ball (P x) r
    have hopen (x : Point k) (r : ℝ) : IsOpen (cube x r) :=
      Metric.isOpen_ball.preimage P.continuous
    have hcubes (x : Point k) : ∃ r > 0, ∀ y ∈ cube x r,
        ‖fderiv ℝ h y - fderiv ℝ h x‖ ≤ e ∧ |graphJac h y - graphJac h x| ≤ e := by
      let dh := fderiv ℝ h ∘ P.symm
      let J := graphJac h ∘ P.symm
      have dhc : Continuous dh := (hh.continuous_fderiv (by simp)).comp P.symm.continuous
      have Jc : Continuous J := (graphJac_continuous hh).comp P.symm.continuous
      have h₁ := dhc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (dh (P x)) he')
      have h₂ := Jc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (J (P x)) he')
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem h₁ h₂)
      refine ⟨r, hr, fun y hy => ?_⟩
      have hb := hsub (show P y ∈ Metric.ball (P x) r from hy)
      exact ⟨(show ‖fderiv ℝ h y - fderiv ℝ h x‖ < (e : ℝ) from
          by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm, dh, Function.comp_apply,
            P.symm_apply_apply] using hb.1).le,
        (show |graphJac h y - graphJac h x| < (e : ℝ) from
          by simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq, J, Function.comp_apply,
            P.symm_apply_apply] using hb.2).le⟩
    choose r hr hb using hcubes
    obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
      (fun x => cube x (r x)) (fun x => hopen x (r x))
      (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr x)⟩)
    let B (i : ℕ) := cube (f i) (r (f i))
    -- Split the measurable test set along the countable cube cover.
    let Q := disjointed (fun i => s ∩ B i)
    have hQs (i : ℕ) : MeasurableSet (Q i) :=
      MeasurableSet.disjointed (fun i => hs.inter (hopen (f i) (r (f i))).measurableSet) i
    have hQcov : ⋃ i, Q i = s := by
      rw [iUnion_disjointed, ← inter_iUnion, inter_eq_self_of_subset_left hf]
    let K := ((1 + e : ℝ≥0) : ℝ≥0∞) ^ (k + 1)
    have hQ (i : ℕ) : H (Q i) ≤ K * μ (Q i) ∧ μ (Q i) ≤ K * H (Q i) := by
      rw [show H (Q i) = (μHE[k] : Measure (Point d)) (graph p ν E h '' Q i) from
        emb.comap_apply _ _]
      exact graph_patch_bounds p ν E hν hE hh (f i)
        ((convex_ball _ _).linear_preimage P.toLinearEquiv.toLinearMap) e
        (fun y hy => (hb _ y hy).1) (fun y hy => (hb _ y hy).2)
        (hQs i) ((disjointed_subset _ i).trans inter_subset_right)
    rw [← hQcov, measure_iUnion (disjoint_disjointed _) hQs,
      measure_iUnion (μ := μ) (disjoint_disjointed _) hQs]
    constructor
    · rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun i => (hQ i).1
    · rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun i => (hQ i).2
  have : (𝓝[>] (0 : ℝ≥0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim (a : ℝ≥0∞) : Tendsto
      (fun e : ℝ≥0 => ((1 + e : ℝ≥0) : ℝ≥0∞) ^ (k + 1) * a) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun e : ℝ≥0 => ((1 + e : ℝ≥0) : ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp (continuous_const.add continuous_id)
    have h0 : Tendsto (fun e : ℝ≥0 => ((1 + e : ℝ≥0) : ℝ≥0∞)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero, ENNReal.coe_one] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun e : ℝ≥0 => ((1 + e : ℝ≥0) : ℝ≥0∞) ^ (k + 1))
        (𝓝[>] 0) (𝓝 1) := by simpa only [one_pow] using ENNReal.Tendsto.pow (n := k + 1) h0
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hp (Or.inl one_ne_zero)
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (hlim _)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with e he using (hcompare e he).1
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (hlim _)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with e he using (hcompare e he).2

/-- Graph area, with the Hausdorff normalization of AKMP L365–373. -/
public theorem GraphSurfaceArea.proof : GraphSurfaceArea.Stmt := by
  intro d D p ν ρ E h _ hρ hg
  let γ := graph p ν E h
  let U := Metric.ball (0 : Point (d - 1)) ρ
  have hE := range_orthogonal hg.2.1
  have hγ : MeasurableEmbedding γ :=
    ((coordinate_graph p ν E hE h).isClosedEmbedding (tangentCoordinate_continuous p E)
      (graph_continuous p ν E hg.2.2.1.continuous)).measurableEmbedding
  have hfront : γ '' U ⊆ frontier D := graph_subset_frontier hρ hg
  change Measure.map γ ((volume.restrict U).withDensity (fun z => ENNReal.ofReal (graphJac h z))) =
    (domainSurface D).restrict (γ '' U)
  ext t ht
  rw [hγ.map_apply, withDensity_apply _ (hγ.measurable ht), Measure.restrict_restrict
      (hγ.measurable ht), domainSurface, Measure.restrict_apply ht,
      Measure.restrict_apply' isClosed_frontier.measurableSet]
  have heq : γ '' (γ ⁻¹' t ∩ U) = t ∩ γ '' U := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
      exact ⟨hz, ⟨z, hzU, rfl⟩⟩
    · rintro ⟨hy, z, hz, rfl⟩
      exact ⟨z, ⟨hy, hz⟩, rfl⟩
  rw [inter_eq_self_of_subset_left (inter_subset_right.trans hfront), ← heq,
    graph_measure_compare p ν E hg.1 hE hg.2.2.1 hγ _ ((hγ.measurable ht).inter
      Metric.isOpen_ball.measurableSet), withDensity_apply _ ((hγ.measurable ht).inter
      Metric.isOpen_ball.measurableSet)]

private def normalCoordinate {d : ℕ} (p ν x : Point d) : ℝ := -inner ℝ (x - p) ν

private theorem normalCoordinate_continuous {d : ℕ} (p ν : Point d) :
    Continuous (normalCoordinate p ν) :=
  ((continuous_id.sub continuous_const).inner continuous_const).neg

private theorem coordinate_decomp {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0})
    (x : Point d) :
    x = p + E (tangentCoordinate p E x) - normalCoordinate p ν x • ν := by
  let t := normalCoordinate p ν x
  have hv : x - p + t • ν ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := by
    rw [hE]
    change inner ℝ (x - p + t • ν) ν = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    exact add_neg_cancel _
  obtain ⟨z, hz⟩ := hv
  change E z = x - p + t • ν at hz
  have hx : x = graph p ν E (fun _ => t) z := by
    rw [graph, hz]
    abel
  have horth := range_orthogonal hE
  have hcoord : tangentCoordinate p E x = z :=
    (congrArg (tangentCoordinate p E) hx).trans (coordinate_graph p ν E horth _ z)
  rwa [hcoord]

private theorem coordinate_bounds {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0})
    (x : Point d) :
    ‖tangentCoordinate p E x‖ ≤ dist x p ∧ |normalCoordinate p ν x| ≤ dist x p := by
  have horth := range_orthogonal hE
  let z := tangentCoordinate p E x
  let t := normalCoordinate p ν x
  have hsub : x - p = E z - t • ν := by
    have h := coordinate_decomp p ν E hν hE x
    change x = p + E z - t • ν at h
    rw [h]
    abel
  have hsq : dist x p ^ 2 = ‖z‖ ^ 2 + |t| ^ 2 := by
    rw [dist_eq_norm, hsub, norm_coordinate_sq E ν hν horth, sq_abs]
  change ‖z‖ ≤ dist x p ∧ |t| ≤ dist x p
  constructor <;> nlinarith [norm_nonneg z, abs_nonneg t, dist_nonneg (x := x) (y := p),
    sq_nonneg ‖z‖, sq_nonneg |t|]

private theorem frontier_ball_subset_graph {d : ℕ} {D : Set (Point d)}
    {p ν : Point d} {ρ r : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph D p ν ρ E h) (hr : r ≤ ρ) :
    Metric.ball p r ∩ frontier D ⊆ graph p ν E h '' Metric.ball 0 r := by
  let z := tangentCoordinate p E
  let t := normalCoordinate p ν
  let C := z ⁻¹' Metric.ball 0 ρ ∩ t ⁻¹' Ioo (-ρ) ρ
  have hz := tangentCoordinate_continuous p E
  have ht := normalCoordinate_continuous p ν
  have hC : IsOpen C := (Metric.isOpen_ball.preimage hz).inter (isOpen_Ioo.preimage ht)
  have hhz : Continuous (h ∘ z) := hg.2.2.1.continuous.comp hz
  have hmem (x) (hx : x ∈ C) : x ∈ D ↔ h (z x) < t x := by
    have hm := hg.2.2.2.2.2.2 _ hx.1 _ hx.2
    rwa [← coordinate_decomp p ν E hg.1 hg.2.1 x] at hm
  intro x hx
  have hb := coordinate_bounds p ν E hg.1 hg.2.1 x
  have hxz : z x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hb.1.trans_lt hx.1
  have hxt : |t x| < ρ := (hb.2.trans_lt hx.1).trans_le hr
  have hxC : x ∈ C := ⟨Metric.ball_subset_ball hr hxz, abs_lt.mp hxt⟩
  have heq : t x = h (z x) := by
    apply le_antisymm
    · by_contra! hlt
      let V := C ∩ {y | h (z y) < t y}
      have hV : IsOpen V := hC.inter (isOpen_lt hhz ht)
      have hVD : V ⊆ D := fun y hy => (hmem y hy.1).2 hy.2
      exact hx.2.2 (interior_maximal hVD hV ⟨hxC, hlt⟩)
    · by_contra! hlt
      let V := C ∩ {y | t y < h (z y)}
      have hV : IsOpen V := hC.inter (isOpen_lt ht hhz)
      obtain ⟨y, hyV, hyD⟩ := mem_closure_iff.mp hx.2.1 V hV ⟨hxC, hlt⟩
      exact (not_lt_of_ge hyV.2.le) ((hmem y hyV.1).1 hyD)
  refine ⟨z x, hxz, ?_⟩
  have hx' := coordinate_decomp p ν E hg.1 hg.2.1 x
  change x = p + E (z x) - t x • ν at hx'
  exact (hx'.trans (by rw [heq]; rfl)).symm

private theorem graph_surface_bound {d : ℕ} {D : Set (Point d)} {p ν : Point d}
    {ρ r M : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hd : 2 ≤ d) (hρ : 0 < ρ) (hr : r ≤ ρ) (hM : 0 ≤ M)
    (hg : BoundaryGraph D p ν ρ E h) (hder : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ M) :
    domainSurface D (Metric.ball p r) ≤ ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) *
      volume (Metric.ball (0 : Point (d - 1)) r) := by
  let γ := graph p ν E h
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let b := Metric.ball p r
  have hmap := GraphSurfaceArea.proof D p ν ρ E h hd hρ hg
  change Measure.map γ ((volume.restrict U).withDensity
    (fun z => ENNReal.ofReal (graphJac h z))) = (domainSurface D).restrict (γ '' U) at hmap
  have hmeas : Measurable γ := (graph_continuous p ν E hg.2.2.1.continuous).measurable
  have hsub : b ∩ frontier D ⊆ γ '' U :=
    (frontier_ball_subset_graph hg hr).trans (image_mono (Metric.ball_subset_ball hr))
  have hmass : ((domainSurface D).restrict (γ '' U)) b = domainSurface D b := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, domainSurface,
      Measure.restrict_apply' isClosed_frontier.measurableSet,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact congrArg (μHE[d - 1] : Measure (Point d)) <|
      subset_antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) (fun x hx => ⟨⟨hx.1, hsub hx⟩, hx.2⟩)
  rw [← hmass, ← hmap, Measure.map_apply hmeas Metric.isOpen_ball.measurableSet,
    withDensity_apply _ (hmeas Metric.isOpen_ball.measurableSet),
    Measure.restrict_restrict (hmeas Metric.isOpen_ball.measurableSet), ← setLIntegral_const]
  have hpre : γ ⁻¹' b ⊆ Metric.ball 0 r := by
    have horth := range_orthogonal hg.2.1
    have hzero : γ 0 = p := by simp [γ, graph, hg.2.2.2.1]
    intro z hz'
    have hd' := (graph_antilipschitz p ν E hg.1 horth h).le_mul_dist z 0
    rw [NNReal.coe_one, one_mul, show graph p ν E h 0 = p from hzero] at hd'
    exact hd'.trans_lt hz'
  refine (lintegral_mono_ae ((ae_restrict_mem
    ((hmeas Metric.isOpen_ball.measurableSet).inter Metric.isOpen_ball.measurableSet)).mono
      (fun z hz => ?_))).trans (lintegral_mono_set (inter_subset_left.trans hpre))
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hb := hder z hz.2
  nlinarith [norm_nonneg (fderiv ℝ h z)]

private def unitBallVolume (k : ℕ) : ℝ :=
  ((volume : Measure (Point k)) (Metric.ball 0 1)).toReal

private theorem volume_ball_zero (k : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : Point k) r) = ENNReal.ofReal (unitBallVolume k * r ^ k) := by
  have hb : (fun x : Point k => r • x) '' Metric.ball 0 1 = Metric.ball 0 r := by
    rw [Metric.smul_image_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one]
  rw [← hb, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume k, image_smul,
    Measure.euclideanHausdorffMeasure_smul₀ _ hr.ne',
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hc : (‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg hr.le]
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, hc, ← ENNReal.ofReal_pow hr.le,
    unitBallVolume, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal measure_ball_ne_top, mul_comm]

private theorem surface_ball_dilate {d : ℕ} (Ω : Domain d) {s : ℝ} (hs : 0 < s)
    (z p : Point d) (r : ℝ) :
    domainSurface (dilatedDomain Ω s z) (Metric.ball (s • p + z) (s * r)) =
      ENNReal.ofReal (s ^ (d - 1)) * domainSurface Ω.interior (Metric.ball p r) := by
  let F : Point d ≃ₜ Point d :=
    (Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addRight z)
  have hF : (F : Point d → Point d) = (fun x => x + z) ∘ (s • ·) := rfl
  have hb : F '' Metric.ball p r = Metric.ball (s • p + z) (s * r) := by
    rw [hF, image_comp, Metric.smul_image_ball hs.ne', Real.norm_of_nonneg hs.le]
    exact (IsometryEquiv.addRight z).image_ball _ _
  have hfront : frontier (dilatedDomain Ω s z) = F '' frontier Ω.interior :=
    (F.image_frontier Ω.interior).symm
  rw [domainSurface, domainSurface, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply Metric.isOpen_ball.measurableSet, ← hb, hfront,
    ← image_inter F.injective, hF, image_comp, (isometry_add_right z).euclideanHausdorffMeasure_image,
    image_smul, Measure.euclideanHausdorffMeasure_smul₀ _ hs.ne']
  have hcoeff : (‖s‖₊ : ℝ≥0∞) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg hs.le]
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, hcoeff, ← ENNReal.ofReal_pow hs.le]

private theorem flat_surface_ball_center {d : ℕ} {ν q : Point d} {a r : ℝ}
    (hν : ‖ν‖ = 1) (hq : q ∈ frontier (halfSpace ν a))
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d)
    (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v ν = 0}) :
    domainSurface (halfSpace ν a) (Metric.ball q r) ≤
      volume (Metric.ball (0 : Point (d - 1)) r) := by
  have hplane : frontier (halfSpace ν a) ⊆ {x | inner ℝ x ν = a} :=
    frontier_lt_subset_eq (continuous_id.inner continuous_const) continuous_const
  let F : Point (d - 1) → Point d := fun x => q + E x
  have hf : Isometry F := (isometry_add_left q).comp E.isometry
  have hsub : Metric.ball q r ∩ frontier (halfSpace ν a) ⊆ F '' Metric.ball 0 r := by
    intro x hx
    have ht : normalCoordinate q ν x = 0 := by
      change -(inner ℝ (x - q) ν) = 0
      have h₁ : inner ℝ x ν = a := hplane hx.2
      have h₂ : inner ℝ q ν = a := hplane hq
      rw [inner_sub_left, h₁, h₂, sub_self, neg_zero]
    have hdecomp := coordinate_decomp q ν E hν hE x
    rw [ht, zero_smul, sub_zero] at hdecomp
    refine ⟨tangentCoordinate q E x, ?_, hdecomp.symm⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinate_bounds q ν E hν hE x).1.trans_lt hx.1
  rw [domainSurface, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1),
    ← hf.euclideanHausdorffMeasure_image]
  exact measure_mono hsub

private theorem domain_surface_center_bound {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    (charts : DomainClassCharts.Stmt) :
    ∃ C > 0, ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ q ∈ frontier D, ∀ r > 0, domainSurface D (Metric.ball q r) ≤
        ENNReal.ofReal (C * r ^ (d - 1)) := by
  obtain ⟨ρ, M, hρ, _, hM, H⟩ := charts Ω hd
  have hlocal (D : Set (Point d)) (n : Point d → Point d) (hD : InDomainClass Ω D n)
      (q : Point d) (hq : q ∈ frontier D) (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ) :
      domainSurface D (Metric.ball q r) ≤
        ENNReal.ofReal ((Real.sqrt (1 + (M 1) ^ 2) * unitBallVolume (d - 1)) * r ^ (d - 1)) := by
    obtain ⟨E, h, hg, hder⟩ := H D n hD q hq
    have hb := graph_surface_bound hd hρ hrρ (hM 1) hg
      (fun y hy => by simpa only [norm_iteratedFDeriv_one] using hder 1 y hy)
    rw [volume_ball_zero _ hr, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc] at hb
    exact hb
  have href : InDomainClass Ω Ω.interior Ω.normal := Or.inl
    ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  have hcompact : IsCompact (frontier Ω.interior) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let U (q : frontier Ω.interior) := Metric.ball (q : Point d) ρ
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, Metric.mem_ball_self hρ⟩)
  let μ := domainSurface Ω.interior
  have hfinite : μ (frontier Ω.interior) < (∞ : ℝ≥0∞) :=
    ((measure_mono hI).trans (measure_biUnion_finset_le I U)).trans_lt
      (ENNReal.sum_lt_top.mpr fun (q : frontier Ω.interior) _ => (hlocal _ _ href q q.2 ρ hρ le_rfl).trans_lt
        ENNReal.ofReal_lt_top)
  let V := unitBallVolume (d - 1)
  let A := Real.sqrt (1 + M 1 ^ 2) * V
  let T := (μ (frontier Ω.interior)).toReal
  let C := 1 + A + V + T / ρ ^ (d - 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hV
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hpow : 0 < ρ ^ (d - 1) := pow_pos hρ _
  have hdiv := div_nonneg hT hpow.le
  have hCA : A ≤ C := by dsimp only [C]; linarith
  have hCV : V ≤ C := by dsimp only [C]; linarith
  have hCT : T / ρ ^ (d - 1) ≤ C := by dsimp only [C]; linarith
  have hC : 0 < C := by dsimp only [C]; linarith
  have hreference (q : Point d) (hq : q ∈ frontier Ω.interior) (r : ℝ) (hr : 0 < r) :
      μ (Metric.ball q r) ≤ ENNReal.ofReal (C * r ^ (d - 1)) := by
    by_cases hrρ : r ≤ ρ
    · exact (hlocal _ _ href q hq r hr hrρ).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCA (pow_nonneg hr.le _)))
    · have hTbound : T ≤ C * r ^ (d - 1) := by
        calc
          T ≤ C * ρ ^ (d - 1) := (div_le_iff₀ hpow).mp hCT
          _ ≤ C * r ^ (d - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le (le_of_not_ge hrρ) _) hC.le
      calc
        μ (Metric.ball q r) ≤ μ (frontier Ω.interior) := by
          change ((μHE[d - 1] : Measure (Point d)).restrict (frontier Ω.interior)) (Metric.ball q r)
            ≤ ((μHE[d - 1] : Measure (Point d)).restrict (frontier Ω.interior)) (frontier Ω.interior)
          rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Measure.restrict_apply_self]
          exact measure_mono inter_subset_right
        _ = ENNReal.ofReal T := (ENNReal.ofReal_toReal hfinite.ne).symm
        _ ≤ ENNReal.ofReal (C * r ^ (d - 1)) := ENNReal.ofReal_le_ofReal hTbound
  refine ⟨C, hC, fun D n hD q hq r hr => ?_⟩
  rcases hD with ⟨s, hs, z, rfl, _⟩ | ⟨ν, hν, a, rfl, hn⟩ | rfl
  · have hs' : 0 < s := zero_lt_one.trans_le hs
    let F : Point d ≃ₜ Point d :=
      (Homeomorph.smulOfNeZero s hs'.ne').trans (Homeomorph.addRight z)
    have hf : frontier (dilatedDomain Ω s z) = F '' frontier Ω.interior :=
      (F.image_frontier Ω.interior).symm
    rw [hf] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    change domainSurface (dilatedDomain Ω s z) (Metric.ball (s • p + z) r) ≤ _
    have hr' : 0 < r / s := div_pos hr hs'
    have hb := surface_ball_dilate Ω hs' z p (r / s)
    rw [show s * (r / s) = r by field_simp] at hb
    rw [hb]
    refine (mul_le_mul_right (hreference p hp (r / s) hr') _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hs'.le _)]
    congr 1
    rw [mul_left_comm, ← mul_pow, show s * (r / s) = r by field_simp]
  · have hm : InDomainClass Ω (halfSpace ν a) n := Or.inr (Or.inl ⟨ν, hν, a, rfl, hn⟩)
    obtain ⟨E, h, hg, _⟩ := H _ n hm q hq
    have hE := hg.2.1
    rw [hn hq] at hE
    exact (flat_surface_ball_center hν hq E hE).trans ((volume_ball_zero _ hr).le.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCV (pow_nonneg hr.le _))))
  · simp at hq

/-- Uniform upper surface growth for the class of domains in AKMP L173–176,
with the half-space convention of SZ16 L773–778. -/
public theorem DomainSurfaceBall.of_inputs (charts : DomainClassCharts.Stmt) :
    DomainSurfaceBall.Stmt := by
  intro d Ω hd
  obtain ⟨C, hC, H⟩ := domain_surface_center_bound Ω hd charts
  refine ⟨C * 2 ^ (d - 1), by positivity, fun D n hD p r hr => ?_⟩
  by_cases hb : (Metric.ball p r ∩ frontier D).Nonempty
  · obtain ⟨q, hqp, hq⟩ := hb
    have hs : Metric.ball p r ⊆ Metric.ball q (2 * r) := by
      intro x hx
      have hqd : dist p q < r := by rw [dist_comm]; exact hqp
      exact (dist_triangle x p q).trans_lt (by linarith [Metric.mem_ball.mp hx])
    refine ((measure_mono hs).trans (H D n hD q hq (2 * r) (by positivity))).trans_eq ?_
    rw [mul_pow, mul_assoc]
  · rw [domainSurface, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.not_nonempty_iff_eq_empty.mp hb, measure_empty]
    exact bot_le

end BoundaryLayers
