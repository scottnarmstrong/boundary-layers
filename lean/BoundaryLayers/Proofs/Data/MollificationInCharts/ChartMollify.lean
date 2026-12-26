/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
public import BoundaryLayers.Statements.Dio.Normals
import BoundaryLayers.Proofs.Data.MollificationInCharts.Mollify
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.SurfaceArea
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Use a finite cover with buffered graph coordinates in PROOF §7.6.
The chart reduction precedes the local argument at SZ17 L1125–1139. -/

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Manifold Topology

noncomputable section

namespace BoundaryLayers

private def chartCoordinate {d : ℕ} (c : Point d)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (x : Point d) : Point (d - 1) :=
  E.toContinuousLinearMap.adjoint (x - c)

private def chartGraph {d : ℕ} (c n : Point d)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ) (z : Point (d - 1)) :
    Point d := c + E z - h z • n

private theorem coordinate_graph {d : ℕ} {c n : Point d}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    (hE : LinearMap.range E.toLinearMap = {v | inner ℝ v n = 0})
    (h : Point (d - 1) → ℝ) :
    LeftInverse (chartCoordinate c E) (chartGraph c n E h) := by
  have hnormal : E.toContinuousLinearMap.adjoint n = 0 := by
    apply ext_inner_left ℝ
    intro z
    have hz : inner ℝ (E z) n = 0 := by
      change E z ∈ {v | inner ℝ v n = 0}
      rw [← hE]
      exact ⟨z, rfl⟩
    rw [adjoint_inner_right, inner_zero_right]
    exact hz
  intro z
  have hv : chartGraph c n E h z - c = E z - h z • n := by
    unfold chartGraph
    abel
  have hself := congrArg (fun T : Point (d - 1) →L[ℝ] Point (d - 1) => T z)
    E.adjoint_comp_self
  change E.toContinuousLinearMap.adjoint (E z) = z at hself
  rw [chartCoordinate, hv, map_sub, map_smul, hnormal, smul_zero, sub_zero]
  exact hself

private theorem coordinate_bound {d : ℕ} (c : Point d)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (x : Point d) :
    ‖chartCoordinate c E x‖ ≤ dist x c := by
  have hE : ‖E.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one (fun z => by simp)
  have hAdj : ‖E.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa using hE
  rw [dist_eq_norm, chartCoordinate]
  exact (E.toContinuousLinearMap.adjoint.le_opNorm (x - c)).trans
    (by simpa using mul_le_mul_of_nonneg_right hAdj (norm_nonneg (x - c)))

private theorem boundary_in_graph {d : ℕ} {D : Set (Point d)} {c n : Point d} {ρ r : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph D c n ρ E h) (hr : r ≤ ρ) :
    Metric.ball c r ∩ frontier D ⊆ chartGraph c n E h '' Metric.ball 0 r := by
  let z := chartCoordinate c E
  let t := fun x : Point d => -inner ℝ (x - c) n
  have hz : Continuous z := E.toContinuousLinearMap.adjoint.continuous.comp
    (continuous_id.sub continuous_const)
  have ht : Continuous t := ((continuous_id.sub continuous_const).inner continuous_const).neg
  have hsplit (x : Point d) : x = chartGraph c n E (fun _ => t x) (z x) := by
    have hw : x - c + t x • n ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := by
      rw [hg.2.1]
      change inner ℝ (x - c + t x • n) n = 0
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hg.1, one_pow, mul_one]
      exact add_neg_cancel _
    obtain ⟨y, hy⟩ := hw
    have hxy : x = chartGraph c n E (fun _ => t x) y := by
      change E y = _ at hy
      unfold chartGraph
      rw [hy]
      abel
    have hzy : z x = y := (congrArg z hxy).trans
      (coordinate_graph hg.2.1 (fun _ => t x) y)
    rwa [hzy]
  let C := z ⁻¹' Metric.ball 0 ρ ∩ t ⁻¹' Ioo (-ρ) ρ
  have hC : IsOpen C := (Metric.isOpen_ball.preimage hz).inter (isOpen_Ioo.preimage ht)
  have hmem (x) (hx : x ∈ C) : x ∈ D ↔ h (z x) < t x := by
    have hh := hg.2.2.2.2.2.2 _ hx.1 _ hx.2
    exact (hsplit x ▸ Iff.rfl : x ∈ D ↔ chartGraph c n E (fun _ => t x) (z x) ∈ D).trans hh
  intro x hx
  have hxz : z x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinate_bound c E x).trans_lt hx.1
  have hxt : |t x| < ρ := by
    have ht' := abs_real_inner_le_norm (x - c) n
    rw [hg.1, mul_one, ← dist_eq_norm] at ht'
    exact ((abs_neg _).trans_le ht').trans_lt (hx.1.trans_le hr)
  have hxC : x ∈ C := ⟨Metric.ball_subset_ball hr hxz, abs_lt.mp hxt⟩
  have hsmooth := hg.2.2.1.continuous.comp hz
  have heq : t x = h (z x) := by
    apply le_antisymm
    · by_contra! hlt
      have hopen : IsOpen (C ∩ {y | h (z y) < t y}) := hC.inter (isOpen_lt hsmooth ht)
      exact hx.2.2 (interior_maximal (fun y hy => (hmem y hy.1).2 hy.2) hopen ⟨hxC, hlt⟩)
    · by_contra! hlt
      have hopen : IsOpen (C ∩ {y | t y < h (z y)}) := hC.inter (isOpen_lt ht hsmooth)
      obtain ⟨y, hy, hyD⟩ := mem_closure_iff.mp hx.2.1 _ hopen ⟨hxC, hlt⟩
      exact hy.2.not_gt ((hmem y hy.1).1 hyD)
  refine ⟨z x, hxz, ?_⟩
  calc
    chartGraph c n E h (z x) = chartGraph c n E (fun _ => t x) (z x) := by
      simp only [chartGraph, heq]
    _ = x := (hsplit x).symm

private theorem chartMeasure_bounds {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    {c : Point d} {ρ : ℝ} (hρ : 0 < ρ)
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior c (Ω.normal c) ρ E h)
    {M : ℝ} (hM : 0 ≤ M) (hder : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ M) :
    let Γ := chartGraph c (Ω.normal c) E h
    let Z := chartCoordinate c E
    (Measure.map Γ (volume.restrict (Metric.ball 0 ρ)) ≤ surface Ω) ∧
    ∀ r, r ≤ ρ → Measure.map Z ((surface Ω).restrict (Metric.ball c r)) ≤
      ENNReal.ofReal (1 + M) • volume.restrict (Metric.ball 0 r) := by
  intro Γ Z
  let U := Metric.ball (0 : Point (d - 1)) ρ
  let J := fun z : Point (d - 1) => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
  let σ := (volume.restrict U).withDensity J
  have hmap : Measure.map Γ σ = (surface Ω).restrict (Γ '' U) :=
    GraphSurfaceArea.proof Ω.interior c (Ω.normal c) ρ E h hd hρ hg
  have hΓ : Measurable Γ := (show Continuous Γ from
    (continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)).measurable
  have hZ : Measurable Z := (E.toContinuousLinearMap.adjoint.continuous.comp
    (continuous_id.sub continuous_const)).measurable
  have hleft := coordinate_graph (c := c) hg.2.1 h
  have hlo : volume.restrict U ≤ σ := by
    rw [← MeasureTheory.withDensity_one (μ := volume.restrict U)]
    refine withDensity_mono (ae_of_all _ fun z => ?_)
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2))
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)]
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖fderiv ℝ h z‖])
  have hhi : σ ≤ ENNReal.ofReal (1 + M) • volume.restrict U := by
    rw [← withDensity_const]
    refine withDensity_mono ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => ?_)
    apply ENNReal.ofReal_le_ofReal
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by
      have hh := hder z hz
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hM (norm_nonneg (fderiv ℝ h z)))]⟩
  refine ⟨(Measure.map_mono hlo hΓ).trans (hmap ▸ Measure.restrict_le_self), fun r hr => ?_⟩
  let V := Metric.ball c r
  have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hsub : ∀ᵐ x ∂(surface Ω).restrict V, x ∈ Γ '' U := by
    filter_upwards [ae_restrict_mem hV, ae_restrict_of_ae
      (ae_restrict_mem (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω)))] with x hx hx'
    exact image_mono (Metric.ball_subset_ball hr) (boundary_in_graph hg hr ⟨hx, hx'⟩)
  have hrestrict : (surface Ω).restrict V = (Measure.map Γ σ).restrict V := by
    rw [hmap, Measure.restrict_comm hV, Measure.restrict_eq_self_of_ae_mem hsub]
  rw [hrestrict, Measure.restrict_map hΓ hV, Measure.map_map hZ hΓ,
    show Z ∘ Γ = id from funext hleft, Measure.map_id]
  have hpre : Γ ⁻¹' V ⊆ Metric.ball 0 r := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, ← hleft z]
    exact (coordinate_bound c E (Γ z)).trans_lt hz
  calc
    σ.restrict (Γ ⁻¹' V) ≤ (ENNReal.ofReal (1 + M) • volume.restrict U).restrict
        (Γ ⁻¹' V) := Measure.restrict_mono le_rfl hhi
    _ ≤ ENNReal.ofReal (1 + M) • volume.restrict (Metric.ball 0 r) := by
      rw [Measure.restrict_smul]
      gcongr
      exact Measure.restrict_le_self

private theorem chartGraph_dist {d : ℕ} {D : Set (Point d)} {c n : Point d} {ρ M : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph D c n ρ E h)
    (hder : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ M)
    {x y : Point (d - 1)} (hx : x ∈ Metric.ball 0 ρ) (hy : y ∈ Metric.ball 0 ρ) :
    dist (chartGraph c n E h x) (chartGraph c n E h y) ≤ (1 + M) * dist x y := by
  have hdiff := (convex_ball (0 : Point (d - 1)) ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hg.2.2.1.differentiable (by simp)).differentiableAt) hder hy hx
  rw [dist_eq_norm, dist_eq_norm]
  have heq : chartGraph c n E h x - chartGraph c n E h y =
      E (x - y) - (h x - h y) • n := by
    simp only [chartGraph, map_sub, sub_smul]
    abel
  rw [heq]
  calc
    _ ≤ ‖E (x - y)‖ + ‖(h x - h y) • n‖ := norm_sub_le _ _
    _ = ‖x - y‖ + ‖h x - h y‖ := by rw [E.norm_map, norm_smul, hg.1, mul_one]
    _ ≤ (1 + M) * ‖x - y‖ := by linarith

private theorem normLp_chart_mono {X F G : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure X} {p : ℝ} {f : X → F} {g : X → G} {B : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : LpBound p μ g B)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : LpBound p μ f B := by
  have hle := eLpNorm_mono_ae hf h (p := exponent p)
  exact ⟨hle.trans_lt hg.1.eLpNorm_lt_top,
    (ENNReal.toReal_mono hg.1.eLpNorm_ne_top hle).trans hg.2⟩

private theorem normLp_chart_add {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {p : ℝ} (hp : 1 ≤ p) {f g : X → F} {A B : ℝ}
    (hf : LpBound p μ f A) (hg : LpBound p μ g B) : LpBound p μ (f + g) (A + B) :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (by
    simpa [exponent] using ENNReal.ofReal_le_ofReal hp)).trans (add_le_add hf.2 hg.2)⟩

private theorem normLp_chart_smul {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure X} {p : ℝ} {f : X → F} {A a : ℝ}
    (ha : 0 ≤ a) (hf : LpBound p μ f A) : LpBound p μ (a • f) (a * A) := by
  refine ⟨hf.1.const_smul a, ?_⟩
  change lpNorm (a • f) (exponent p) μ ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hf.2 ha

private theorem chart_pullback {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] {μ : Measure X} {ν : Measure Y} {Γ : X → Y} {f : Y → F}
    {p : ℝ≥0∞} (hΓ : Measurable Γ) (hmap : Measure.map Γ μ ≤ ν) (hf : MemLp f p ν) :
    MemLp (f ∘ Γ) p μ ∧ lpNorm (f ∘ Γ) p μ ≤ lpNorm f p ν := by
  have hf' := hf.mono_measure hmap
  refine ⟨hf'.comp_of_map hΓ.aemeasurable, ?_⟩
  simp only [← toReal_eLpNorm, ← eLpNorm_map_measure hf'.aestronglyMeasurable hΓ.aemeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hmap)

private theorem chart_transfer {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] {μ : Measure X} {ν : Measure Y} {Z : Y → X} {f : X → F}
    (hZ : Measurable Z) {J : ℝ} (hJ : 0 < J)
    (hmap : Measure.map Z ν ≤ ENNReal.ofReal J • μ) {p : ℝ} (hp : 0 < p) {B : ℝ}
    (hf : LpBound p μ f B) : LpBound p ν (f ∘ Z) (J ^ p⁻¹ * B) := by
  have hm := hf.1.smul_measure (c := ENNReal.ofReal J) ENNReal.ofReal_ne_top
  have hpb := chart_pullback hZ hmap hm
  refine ⟨hpb.1, hpb.2.trans ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_smul_measure_of_ne_zero (by simp [hJ]) (p := exponent p),
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hJ.le,
    one_div, ENNReal.toReal_inv, show (exponent p).toReal = p from ENNReal.toReal_ofReal hp.le,
    toReal_eLpNorm]
  exact mul_le_mul_of_nonneg_left hf.2 (Real.rpow_nonneg hJ.le _)

private theorem inverse_weight_memLp {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) (hq : γ * p < (d : ℝ) - 1)
    (hm : DioInverseMoment.Stmt (d := d)) :
    MemLp (fun x => boundaryKappa Ω x ^ (-γ)) (exponent p) (surface Ω) := by
  have hq' : γ * p < ((d - 1 : ℕ) : ℝ) := by rwa [Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨_, _, hi, _⟩ := hm hd Ω (γ * p) (mul_pos hγ hp) hq'
  obtain ⟨hkm, hkg, _⟩ := DioBoundaryTail.proof hd Ω
  have hwm : Measurable (fun x => boundaryKappa Ω x ^ (-γ)) :=
    hkm.pow_const (-γ)
  refine (integrable_norm_rpow_iff hwm.aestronglyMeasurable
    (by simp [exponent, hp]) (by simp [exponent])).1 ?_
  rw [show (exponent p).toReal = p from ENNReal.toReal_ofReal hp.le]
  refine hi.congr (hkg.mono fun x hx => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le,
    neg_mul]

private theorem chart_local_approx {d : ℕ} {ι : Type} [Fintype ι] (Ω : Domain d)
    {p γ R ρ A : ℝ} (hp : 2 ≤ p) (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hA : 0 ≤ A)
    {c : Point d} {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior c (Ω.normal c) ρ E h)
    (hder : ∀ z ∈ Metric.ball 0 ρ, ‖fderiv ℝ h z‖ ≤ A)
    (hgood : ∀ᵐ x ∂surface Ω, 0 < boundaryKappa Ω x)
    (hw : MemLp (fun x => boundaryKappa Ω x ^ (-γ)) (exponent p) (surface Ω))
    (hmap : Measure.map (chartGraph c (Ω.normal c) E h)
      (volume.restrict (Metric.ball 0 ρ)) ≤ surface Ω) :
    ∃ C₁ ≥ 0, ∀ (u : Point d → Vec ι) (B : ℝ), 0 ≤ B → MemLp u ⊤ (surface Ω) →
    (∀ᵐ x ∂surface Ω, ‖u x‖ ≤ B) → DataTwoPointBound Ω γ u B →
    let Γ := chartGraph c (Ω.normal c) E h
    let μ := (volume : Measure (Point (d - 1))).restrict (Metric.ball 0 (2 * R))
    let ν := (volume : Measure (Point (d - 1))).restrict (Metric.ball 0 R)
    let C₀ := μ.real univ ^ p⁻¹
    ∃ v : ℕ → Point (d - 1) → Vec ι, (∀ j, ContDiff ℝ ∞ (v j)) ∧
      (∀ j, LpBound p ν (v j) (C₀ * B) ∧ LpBound p ν (fderiv ℝ (v j)) (C₁ * B)) ∧
      (∀ j, MemLp (v j - u ∘ Γ) 2 ν) ∧
      Tendsto (fun j => normLp 2 ν (v j - u ∘ Γ)) atTop (𝓝 0) := by
  obtain ⟨L, hL, hloc⟩ := DataLocalMollify.proof (d - 1) p R hp hR
  let w := fun x => boundaryKappa Ω x ^ (-γ)
  let D := (1 + A) * normLp p (surface Ω) w
  have hD : 0 ≤ D := mul_nonneg (by linarith) lpNorm_nonneg
  refine ⟨L * D, mul_nonneg hL.le hD, ?_⟩
  intro u B hB hu huB hpair Γ μ ν C₀
  have hΓ : Measurable Γ := (show Continuous Γ from
    (continuous_const.add E.continuous).sub (hg.2.2.1.continuous.smul continuous_const)).measurable
  have hmap' : Measure.map Γ μ ≤ surface Ω :=
    (Measure.map_mono (Measure.restrict_mono (Metric.ball_subset_ball hRρ) le_rfl) hΓ).trans hmap
  have hwp := chart_pullback hΓ hmap' hw
  have hup := (chart_pullback hΓ hmap' hu).1
  have haep {P : Point d → Prop} (hP : ∀ᵐ x ∂surface Ω, P x) : ∀ᵐ z ∂μ, P (Γ z) :=
    ae_of_ae_map hΓ.aemeasurable (ae_mono hmap' hP)
  let S := {z ∈ Metric.ball (0 : Point (d - 1)) (2 * R) |
    Γ z ∈ boundary Ω ∧ 0 < boundaryKappa Ω (Γ z)}
  have hS : ∀ᵐ z ∂μ, z ∈ S := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      haep (ae_restrict_mem (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω))),
      haep hgood] with z hz hb hk
    exact ⟨hz, hb, hk⟩
  let W := (((1 + A) * B) : ℝ) • (w ∘ Γ)
  have hW : LpBound p μ W (D * B) := by
    convert normLp_chart_smul (mul_nonneg (show 0 ≤ 1 + A by linarith) hB) hwp using 1
    dsimp only [D, normLp]
    ring
  have hpairs : ∀ x ∈ S, ∀ y ∈ S, ‖(u ∘ Γ) x - (u ∘ Γ) y‖ ≤ dist x y * (W x + W y) := by
    intro x hx y hy
    have hdist := chartGraph_dist hg hder (Metric.ball_subset_ball hRρ hx.1)
      (Metric.ball_subset_ball hRρ hy.1)
    have hn (z) (hz : z ∈ S) : 0 ≤ w (Γ z) := Real.rpow_nonneg hz.2.2.le _
    calc
      _ ≤ B * dist (Γ x) (Γ y) * (w (Γ x) + w (Γ y)) :=
        hpair.2 _ hx.2.1 hx.2.2 _ hy.2.1 hy.2.2
      _ ≤ B * ((1 + A) * dist x y) * (w (Γ x) + w (Γ y)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hB)
          (add_nonneg (hn x hx) (hn y hy))
      _ = _ := by simp only [W, Pi.smul_apply, smul_eq_mul, Function.comp_apply]; ring
  obtain ⟨v, hv, hdv, hvB, he, ht⟩ := hloc (u ∘ Γ) W S (D * B) (mul_nonneg hD hB) hup hW hS hpairs
  have hp₀ : 0 < p := by linarith
  have hzero : exponent p ≠ 0 := by simp [exponent, hp₀]
  have : IsFiniteMeasure μ := ⟨by
    change volume.restrict (Metric.ball (0 : Point (d - 1)) (2 * R)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hconst : MemLp (fun _ : Point (d - 1) => B) (exponent p) μ := memLp_const B
  have hCn : normLp p μ (fun _ => B) = C₀ * B := by
    rw [normLp, lpNorm_const' hzero (by simp [exponent]), Real.norm_eq_abs, abs_of_nonneg hB,
      show (exponent p).toReal = p from ENNReal.toReal_ofReal hp₀.le, mul_comm]
  have hval : normLp p μ (u ∘ Γ) ≤ C₀ * B :=
    (normLp_chart_mono hup.aestronglyMeasurable ⟨hconst, hCn.le⟩
      ((haep huB).mono fun _ hx => by simpa [Real.norm_eq_abs, abs_of_nonneg hB] using hx)).2
  exact ⟨v, hv, fun j => ⟨⟨(hvB j).1, (hvB j).2.trans hval⟩,
    ⟨(hdv j).1, (hdv j).2.trans_eq (by ring)⟩⟩, he, ht⟩

private theorem chart_bound_from_restrict {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure X} {V : Set X}
    {p : ℝ} {f : X → F} {g : X → G} {A : ℝ} (hV : MeasurableSet V)
    (hzero : ∀ x ∉ V, f x = 0) (hf : AEStronglyMeasurable f (μ.restrict V))
    (hg : LpBound p (μ.restrict V) g A)
    (hle : ∀ᵐ x ∂μ.restrict V, ‖f x‖ ≤ ‖g x‖) : LpBound p μ f A := by
  have hF := normLp_chart_mono hf hg hle
  have he : V.indicator f = f := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hzero x hx]
  refine ⟨he ▸ (memLp_indicator_iff_restrict hV).2 hF.1, ?_⟩
  rw [normLp, ← toReal_eLpNorm, ← he, eLpNorm_indicator_eq_eLpNorm_restrict hV, toReal_eLpNorm]
  exact hF.2

private theorem chart_extension_derivative {d : ℕ} {ι : Type} [Fintype ι] (c : Point d)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) {φ : Point d → ℝ}
    {v : Point (d - 1) → Vec ι} (hφ : ContDiff ℝ ∞ φ) (hv : ContDiff ℝ ∞ v)
    (hφ1 : ∀ x, ‖φ x‖ ≤ 1) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ φ x‖ ≤ K) (x : Point d) :
    ‖fderiv ℝ (fun y => φ y • v (chartCoordinate c E y)) x‖ ≤
      ‖fderiv ℝ v (chartCoordinate c E x)‖ + K * ‖v (chartCoordinate c E x)‖ := by
  let Z := chartCoordinate c E
  let T := E.toContinuousLinearMap.adjoint
  have hT : ‖T‖ ≤ 1 := by
    change ‖E.toContinuousLinearMap.adjoint‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact opNorm_le_bound _ zero_le_one (fun z => by simp)
  have hZ : HasFDerivAt Z T x := by
    have h := T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    change HasFDerivAt (fun y => T (y - c)) T x
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h
  have hdv := ((hv.differentiable (by simp)).differentiableAt (x := Z x)).hasFDerivAt.comp x hZ
  have hdp := ((hφ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
  have hd := (hdp.smul hdv).fderiv
  change fderiv ℝ (fun y => φ y • v (Z y)) x = _ at hd
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφ1 x)).trans ?_
    exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
  · rw [norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

private theorem chart_extend_sequence {d : ℕ} {ι : Type} [Fintype ι] (Ω : Domain d)
    {c : Point d} {ρ R p J : ℝ} (hRρ : R ≤ ρ) (hp : 1 ≤ p) (hJ : 0 < J)
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hg : BoundaryGraph Ω.interior c (Ω.normal c) ρ E h) {φ : Point d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ x, ‖φ x‖ ≤ 1)
    (hφS : tsupport φ ⊆ Metric.ball c R) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, ‖fderiv ℝ φ x‖ ≤ K)
    (hmap : Measure.map (chartCoordinate c E) ((surface Ω).restrict (Metric.ball c R)) ≤
      ENNReal.ofReal J • volume.restrict (Metric.ball 0 R))
    {u : Point d → Vec ι} (hu : AEStronglyMeasurable u (surface Ω))
    {v : ℕ → Point (d - 1) → Vec ι} (hv : ∀ j, ContDiff ℝ ∞ (v j))
    {C₀ C₁ B : ℝ}
    (hb : ∀ j, LpBound p (volume.restrict (Metric.ball 0 R)) (v j) (C₀ * B) ∧
      LpBound p (volume.restrict (Metric.ball 0 R)) (fderiv ℝ (v j)) (C₁ * B))
    (he : ∀ j, MemLp (v j - u ∘ chartGraph c (Ω.normal c) E h) 2
      (volume.restrict (Metric.ball 0 R)))
    (ht : Tendsto (fun j => normLp 2 (volume.restrict (Metric.ball 0 R))
      (v j - u ∘ chartGraph c (Ω.normal c) E h)) atTop (𝓝 0)) :
    let Z := chartCoordinate c E
    let V := fun j x => φ x • v j (Z x)
    let err := fun j x => φ x • (v j (Z x) - u x)
    (∀ j, ContDiff ℝ ∞ (V j)) ∧
    (∀ j, LpBound p (surface Ω) (V j) ((J ^ p⁻¹ * C₀) * B)) ∧
    (∀ j, LpBound p (surface Ω) (fderiv ℝ (V j)) ((J ^ p⁻¹ * (C₁ + K * C₀)) * B)) ∧
    (∀ j, MemLp (err j) 2 (surface Ω)) ∧
    Tendsto (fun j => normLp 2 (surface Ω) (err j)) atTop (𝓝 0) := by
  intro Z V err
  let U := Metric.ball c R
  let μ := (surface Ω).restrict U
  let ν := (volume : Measure (Point (d - 1))).restrict (Metric.ball 0 R)
  let Γ := chartGraph c (Ω.normal c) E h
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hZv : ContDiff ℝ ∞ Z := E.toContinuousLinearMap.adjoint.contDiff.comp
    (contDiff_id.sub contDiff_const)
  have hVs (j) : ContDiff ℝ ∞ (V j) := hφ.smul ((hv j).comp hZv)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hφ0 (x) (hx : x ∉ U) : φ x = 0 :=
    notMem_support.mp (fun hs => hx (hφS (subset_closure hs)))
  have hV0 (j) (x) (hx : x ∉ U) : V j x = 0 := by simp [V, hφ0 x hx]
  have hbv (j) : LpBound p (surface Ω) (V j) ((J ^ p⁻¹ * C₀) * B) := by
    have hpb := chart_transfer hZv.continuous.measurable hJ hmap hp₀ (hb j).1
    convert chart_bound_from_restrict hU (hV0 j) (hVs j).continuous.aestronglyMeasurable hpb
      (.of_forall fun x => ?_) using 1
    · ring
    · change ‖φ x • v j (Z x)‖ ≤ ‖v j (Z x)‖
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 x)
  have hbd (j) : LpBound p (surface Ω) (fderiv ℝ (V j)) ((J ^ p⁻¹ * (C₁ + K * C₀)) * B) := by
    let f : Point (d - 1) → ℝ := fun z => ‖fderiv ℝ (v j) z‖
    let g : Point (d - 1) → ℝ := fun z => ‖v j z‖
    have hf : LpBound p ν f (C₁ * B) :=
      ⟨(hb j).2.1.norm, (lpNorm_norm (hb j).2.1.aestronglyMeasurable _).trans_le (hb j).2.2⟩
    have hg' : LpBound p ν g (C₀ * B) :=
      ⟨(hb j).1.1.norm, (lpNorm_norm (hb j).1.1.aestronglyMeasurable _).trans_le (hb j).1.2⟩
    have hpb := chart_transfer hZv.continuous.measurable hJ hmap hp₀
      (normLp_chart_add hp hf (normLp_chart_smul hK₀ hg'))
    have hts : tsupport (V j) ⊆ tsupport φ :=
      closure_mono (support_smul_subset_left φ (v j ∘ Z))
    have hdz (x) (hx : x ∉ U) : fderiv ℝ (V j) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun hm => hx (hφS (hts hm)))
    convert chart_bound_from_restrict hU hdz
      ((hVs j).continuous_fderiv (by simp)).aestronglyMeasurable hpb (.of_forall fun x => ?_) using 1
    · ring
    · change ‖fderiv ℝ (V j) x‖ ≤ ‖f (Z x) + K * g (Z x)‖
      exact (chart_extension_derivative c E hφ (hv j) hφ1 hK x).trans (le_abs_self _)
  have herr (j) : LpBound 2 (surface Ω) (err j)
      (J ^ ((2 : ℝ)⁻¹) * normLp 2 ν (v j - u ∘ Γ)) := by
    have he' : LpBound 2 ν (v j - u ∘ Γ) (normLp 2 ν (v j - u ∘ Γ)) :=
      ⟨by simpa [exponent] using he j, le_rfl⟩
    have hpb := chart_transfer hZv.continuous.measurable hJ hmap (by norm_num : 0 < (2 : ℝ)) he'
    have hz0 (x) (hx : x ∉ U) : err j x = 0 := by simp [err, hφ0 x hx]
    have hem : AEStronglyMeasurable (err j) μ := hφ.continuous.aestronglyMeasurable.smul
      (((hv j).continuous.comp hZv.continuous).aestronglyMeasurable.sub
        (hu.mono_measure Measure.restrict_le_self))
    refine chart_bound_from_restrict hU hz0 hem hpb ?_
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae
      (ae_restrict_mem (isClosed_frontier.measurableSet : MeasurableSet (boundary Ω)))] with x hx hxΩ
    obtain ⟨z, _, hz⟩ := boundary_in_graph hg hRρ ⟨hx, hxΩ⟩
    have hzx : Z x = z := (congrArg Z hz.symm).trans (coordinate_graph (c := c) hg.2.1 h z)
    change ‖φ x • (v j (Z x) - u x)‖ ≤ ‖v j (Z x) - u (Γ (Z x))‖
    rw [hzx, show Γ z = x from hz, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 x)
  refine ⟨hVs, hbv, hbd, fun j => by simpa [exponent] using (herr j).1, ?_⟩
  exact squeeze_zero (fun _ => lpNorm_nonneg) (fun j => (herr j).2) (by
    simpa only [mul_zero] using ht.const_mul (J ^ ((2 : ℝ)⁻¹)))

private theorem fixed_chart_partition {d : ℕ} (Ω : Domain d) {R : ℝ} (hR : 0 < R) :
    ∃ t : Finset (boundary Ω), ∃ (φ : t → Point d → ℝ) (K : t → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i x, ‖φ i x‖ ≤ 1) ∧
      (∀ i, tsupport (φ i) ⊆ Metric.ball (i.1 : Point d) R) ∧
      (∀ i, 0 ≤ K i) ∧ (∀ i x, ‖fderiv ℝ (φ i) x‖ ≤ K i) ∧
      ∀ x ∈ boundary Ω, ∑ i, φ i x = 1 := by
  classical
  have hc : IsCompact (boundary Ω) :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_frontier, Ω.bounded.closure.subset frontier_subset_closure⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun i : boundary Ω => Metric.ball (i : Point d) R) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hR⟩)
  let U : t → Set (Point d) := fun i => Metric.ball (i.1 : Point d) R
  have hcover : boundary Ω ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hi', hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.2 ⟨⟨i, hi'⟩, hix⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Point d)) isClosed_frontier U (fun _ => Metric.isOpen_ball) hcover
  have hs (i : t) : ContDiff ℝ ∞ (φ i : Point d → ℝ) :=
    contMDiff_iff_contDiff.mp (φ i).contMDiff
  have hK (i : t) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖fderiv ℝ (φ i : Point d → ℝ) x‖ ≤ K := by
    have hh : HasCompactSupport (φ i : Point d → ℝ) :=
      (isCompact_closedBall (i.1 : Point d) R).of_isClosed_subset (isClosed_tsupport _)
        ((hφ i).trans Metric.ball_subset_closedBall)
    obtain ⟨K, hK⟩ := (hh.fderiv ℝ).exists_bound_of_continuous ((hs i).continuous_fderiv (by simp))
    exact ⟨K, (norm_nonneg _).trans (hK 0), hK⟩
  choose K hK hKD using hK
  refine ⟨t, fun i => φ i, K, hs, fun i x => ?_, hφ, hK, hKD, fun x hx => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (φ.nonneg i x)]
    exact φ.le_one i x
  · simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one hx

private theorem chart_tangent_bound {d : ℕ} {ι : Type} [Fintype ι] (Ω : Domain d)
    {u : Point d → Vec ι} (hu : ContDiff ℝ ∞ u) {p A : ℝ}
    (hD : LpBound p (surface Ω) (fderiv ℝ u) A) :
    LpBound p (surface Ω) (dataClassicalTangent Ω u)
      ((2 * Real.sqrt (Fintype.card (ι × Fin d))) * A) := by
  let T := 2 * Real.sqrt (Fintype.card (ι × Fin d))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨U, _, hU, hN⟩ := Ω.smoothNormal
  have hnc : ContinuousOn Ω.normal (boundary Ω) := hN.continuousOn.mono hU
  have hdc := (hu.continuous_fderiv (by simp)).continuousOn (s := boundary Ω)
  have hm : AEStronglyMeasurable (dataClassicalTangent Ω u) (surface Ω) := by
    apply ContinuousOn.aestronglyMeasurable _ isClosed_frontier.measurableSet
    unfold dataClassicalTangent vec
    apply (PiLp.continuous_toLp 2 (fun _ : ι × Fin d => ℝ)).comp_continuousOn
    apply continuousOn_pi.2
    intro i
    apply (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i.1).comp_continuousOn
    have hi : ContinuousOn (fun y => inner ℝ (Ω.normal y) (basis i.2)) (boundary Ω) :=
      hnc.inner continuousOn_const
    exact hdc.clm_apply (continuousOn_const.sub (hi.smul hnc))
  refine normLp_chart_mono hm (normLp_chart_smul hT hD) ?_
  obtain ⟨_, _, _, hunit⟩ := Ω.definingFunction
  filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet :
    MeasurableSet (boundary Ω))] with x hx
  have hn := (hunit x hx).2.1
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT]
  have hcoord (i : ι × Fin d) : ‖dataClassicalTangent Ω u x i‖ ≤ 2 * ‖fderiv ℝ u x‖ := by
    have hb : ‖basis i.2‖ = 1 := by simp [basis, EuclideanSpace.single, PiLp.norm_single]
    have hpr : ‖project (Ω.normal x) (basis i.2)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hn, hb, mul_one]
      have hh := abs_real_inner_le_norm (Ω.normal x) (basis i.2)
      rw [hn, hb, one_mul] at hh
      linarith
    change ‖(fderiv ℝ u x (project (Ω.normal x) (basis i.2))) i.1‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ u x (project (Ω.normal x) (basis i.2))‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖fderiv ℝ u x‖ * ‖project (Ω.normal x) (basis i.2)‖ := (fderiv ℝ u x).le_opNorm _
      _ ≤ ‖fderiv ℝ u x‖ * 2 := mul_le_mul_of_nonneg_left hpr (norm_nonneg _)
      _ = _ := mul_comm _ _
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : ι × Fin d, (2 * ‖fderiv ℝ u x‖) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      unfold T
      ring

private theorem chart_sum_bound {X F τ : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [Fintype τ] {μ : Measure X} {p : ℝ} (hp : 1 ≤ p)
    {f : τ → X → F} {A : τ → ℝ} (hf : ∀ i, LpBound p μ (f i) (A i)) :
    LpBound p μ (fun x => ∑ i, f i x) (∑ i, A i) := by
  have hpe : 1 ≤ exponent p := by simpa [exponent] using ENNReal.ofReal_le_ofReal hp
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => (hf i).1), ?_⟩
  have hs := lpNorm_sum_le (s := Finset.univ) (fun i _ => (hf i).1) hpe
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i from funext (fun _ => (Finset.sum_apply _ _ _).symm)]
  exact hs.trans (Finset.sum_le_sum fun i _ => (hf i).2)

private theorem chart_error_sum {d : ℕ} {ι : Type} [Fintype ι] {τ : Type*} [Fintype τ]
    (Ω : Domain d) (φ : τ → Point d → ℝ) (hφ : ∀ x ∈ boundary Ω, ∑ i, φ i x = 1)
    (u : Point d → Vec ι) (V err : τ → ℕ → Point d → Vec ι)
    (heq : ∀ i j x, err i j x = V i j x - φ i x • u x)
    (he : ∀ i j, MemLp (err i j) 2 (surface Ω))
    (ht : ∀ i, Tendsto (fun j => normLp 2 (surface Ω) (err i j)) atTop (𝓝 0)) :
    let v := fun j x => ∑ i, V i j x
    (∀ j, MemLp (v j - u) 2 (surface Ω)) ∧
    Tendsto (fun j => normLp 2 (surface Ω) (v j - u)) atTop (𝓝 0) := by
  intro v
  have hae (j) : (v j - u) =ᵐ[surface Ω] (fun x => ∑ i, err i j x) := by
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet :
      MeasurableSet (boundary Ω))] with x hx
    simp only [heq, Finset.sum_sub_distrib, ← Finset.sum_smul, hφ x hx, one_smul, v, Pi.sub_apply]
  have hsum (j) := chart_sum_bound (p := 2) (by norm_num)
    (fun i => show LpBound 2 (surface Ω) (err i j) (normLp 2 (surface Ω) (err i j)) from
      ⟨by simpa [exponent] using he i j, le_rfl⟩)
  refine ⟨fun j => (memLp_congr_ae (hae j)).2 (by simpa [exponent] using (hsum j).1), ?_⟩
  refine squeeze_zero (g := fun j => ∑ i, normLp 2 (surface Ω) (err i j))
    (fun _ => lpNorm_nonneg) (fun j => ?_) ?_
  · rw [normLp, ← toReal_eLpNorm, eLpNorm_congr_ae (hae j), toReal_eLpNorm]
    exact (hsum j).2
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => ht i)

/-- Finite graph partition with a buffer and the graph area identity. PROOF §7.6,
SZ17 L1125–1139 and L1156–1183. -/
public theorem DataChartMollify.of_inputs
    (hm : DataMeasurableFromPairs.Stmt) (hmom : ∀ {d : ℕ}, DioInverseMoment.Stmt (d := d)) :
    DataChartMollify.Stmt := by
  classical
  intro d Ω hd ι _ p γ hp hγ hq
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨ρ, M, hρ, _, hM, hc⟩ := DomainClassCharts.proof Ω hd
  let R := ρ / 4
  have hR : 0 < R := div_pos hρ four_pos
  have hRρ : R ≤ ρ := by dsimp [R]; linarith
  have hRρ' : 2 * R ≤ ρ := by dsimp [R]; linarith
  obtain ⟨t, φ, K, hφ, hφ1, hφS, hK₀, hK, hφsum⟩ := fixed_chart_partition Ω hR
  have hcharts (i : t) := hc Ω.interior Ω.normal hclass (i.1 : Point d) i.1.2
  choose E h hgraph hder using hcharts
  have hder' (i : t) (z) (hz : z ∈ Metric.ball 0 ρ) : ‖fderiv ℝ (h i) z‖ ≤ M 1 := by
    simpa only [norm_iteratedFDeriv_one] using hder i 1 z hz
  let Γ i := chartGraph (i.1 : Point d) (Ω.normal i.1) (E i) (h i)
  let Z i := chartCoordinate (i.1 : Point d) (E i)
  let J := 1 + M 1
  have hJ : 0 < J := by dsimp [J]; linarith [hM 1]
  have hmap (i : t) := chartMeasure_bounds Ω hd hρ (hgraph i) (hM 1) (hder' i)
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ : 0 < p := by linarith
  obtain ⟨_, hgood, _⟩ := DioBoundaryTail.proof hd Ω
  have hw := inverse_weight_memLp Ω hd hp₀ hγ hq hmom
  have hlocal (i : t) := chart_local_approx (ι := ι) Ω hp hR hRρ' (hM 1) (hgraph i)
    (hder' i) (hgood.mono (fun _ hx => hx.1)) hw (hmap i).1
  choose C₁ hC₁ hlocal using hlocal
  let μ := (volume : Measure (Point (d - 1))).restrict (Metric.ball 0 (2 * R))
  let C₀ := μ.real univ ^ p⁻¹
  let Cv := ∑ _i : t, J ^ p⁻¹ * C₀
  let Cd := ∑ i : t, J ^ p⁻¹ * (C₁ i + K i * C₀)
  let T := 2 * Real.sqrt (Fintype.card (ι × Fin d))
  have hCv : 0 ≤ Cv := Finset.sum_nonneg (fun _ _ => by positivity)
  have hCd : 0 ≤ Cd := Finset.sum_nonneg (fun i _ => by
    have := hC₁ i
    have := hK₀ i
    positivity)
  refine ⟨1 + Cv + T * Cd, by positivity, ?_⟩
  intro u B hB hpairs
  obtain ⟨hu, huB⟩ := hm Ω hd u γ B hγ hB hpairs
  have hf (i : t) := hlocal i u B hB hu huB hpairs
  choose w hws hwb hwe hwt using hf
  let V := fun (i : t) j x => φ i x • w i j (Z i x)
  let err := fun (i : t) j x => φ i x • (w i j (Z i x) - u x)
  have hpatch (i : t) := chart_extend_sequence Ω hRρ hp₁ hJ (hgraph i)
    (hφ i) (hφ1 i) (hφS i) (hK₀ i) (hK i) ((hmap i).2 R hRρ)
    hu.aestronglyMeasurable (hws i) (hwb i) (hwe i) (hwt i)
  let v := fun j x => ∑ i, V i j x
  have hs (j : ℕ) : ContDiff ℝ ∞ (v j) := ContDiff.sum (fun i _ => (hpatch i).1 j)
  have hbound (j : ℕ) : LpBound p (surface Ω) (v j) (Cv * B) := by
    have hvb := chart_sum_bound hp₁ (fun i => (hpatch i).2.1 j)
    change LpBound p (surface Ω) (v j) (∑ _i : t, (J ^ p⁻¹ * C₀) * B) at hvb
    rw [← Finset.sum_mul] at hvb
    exact hvb
  have hdB (j : ℕ) : LpBound p (surface Ω) (fderiv ℝ (v j)) (Cd * B) := by
    have heq : fderiv ℝ (v j) = fun x => ∑ i, fderiv ℝ (V i j) x := by
      funext x
      exact fderiv_fun_sum (fun i _ => ((hpatch i).1 j).differentiable (by simp) x)
    rw [heq]
    have hdb := chart_sum_bound hp₁ (fun i => (hpatch i).2.2.1 j)
    change LpBound p (surface Ω) (fun x => ∑ i, fderiv ℝ (V i j) x)
      (∑ i : t, (J ^ p⁻¹ * (C₁ i + K i * C₀)) * B) at hdb
    rw [← Finset.sum_mul] at hdb
    exact hdb
  have heq (i : t) (j : ℕ) (x : Point d) : err i j x = V i j x - φ i x • u x :=
    smul_sub (φ i x) (w i j (Z i x)) (u x)
  obtain ⟨he, ht⟩ := chart_error_sum Ω φ hφsum u V err heq (fun i => (hpatch i).2.2.2.1)
    (fun i => (hpatch i).2.2.2.2)
  refine ⟨v, fun j => ⟨univ, isOpen_univ, subset_univ _, (hs j).contDiffOn⟩,
    fun j => ⟨⟨(hbound j).1, (hbound j).2.trans ?_⟩, ?_⟩, he, ht⟩
  · apply mul_le_mul_of_nonneg_right _ hB
    have : 0 ≤ T * Cd := by positivity
    linarith
  · have hd := chart_tangent_bound Ω (hs j) (hdB j)
    refine ⟨hd.1, hd.2.trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hB

end BoundaryLayers
