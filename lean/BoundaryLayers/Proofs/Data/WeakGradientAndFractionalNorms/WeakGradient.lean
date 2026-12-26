/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
public import BoundaryLayers.Statements.Found.Integration
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Weak closure of the surface gradient in SZ17 L279–283 and L1140–1154. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

private theorem hilbert_subsequence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : ℕ → H) {R : ℝ}
    (hf : ∀ j, ‖f j‖ ≤ R) :
    ∃ g : H, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (f (j n))) atTop (𝓝 (L g)) := by
  let V := (Submodule.span ℝ (range f)).topologicalClosure
  have hV : IsClosed (V : Set H) := isClosed_closure
  let : CompleteSpace V := hV.completeSpace_coe
  let : TopologicalSpace.SeparableSpace V :=
    (countable_range f).isSeparable.span.closure.separableSpace
  let fV (n : ℕ) : V := ⟨f n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  let F (n : ℕ) := (InnerProductSpace.toDual ℝ V (fV n)).toWeakDual
  have hF : ∀ n, F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R := by
    intro n
    change InnerProductSpace.toDual ℝ V (fV n) ∈ Metric.closedBall (0 : StrongDual ℝ V) R
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hf n
  obtain ⟨G, _, j, hj, hG⟩ := (WeakDual.isSeqCompact_closedBall ℝ V (0 : StrongDual ℝ V) R) hF
  let gV := (InnerProductSpace.toDual ℝ V).symm G.toStrongDual
  refine ⟨gV, j, hj, fun L => ?_⟩
  let w := (InnerProductSpace.toDual ℝ V).symm (L.comp V.subtypeL)
  have hw (v : V) : inner ℝ w v = L v := by
    change InnerProductSpace.toDual ℝ V w v = L v
    simp [w]
  have he := (WeakDual.eval_continuous w).continuousAt.tendsto.comp hG
  have hg : G w = L gV := by
    rw [← hw gV, real_inner_comm gV w, ← InnerProductSpace.toDual_apply_apply]
    change G.toStrongDual w = InnerProductSpace.toDual ℝ V gV w
    simp [gV]
  rw [hg] at he
  convert he using 1
  ext n
  change L (fV (j n) : H) = InnerProductSpace.toDual ℝ V (fV (j n)) w
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, hw]

private theorem strong_approximation {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : ℕ → H} {g : H}
    (hw : ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (f n)) atTop (𝓝 (L g))) :
    ∃ a : ℕ → H, (∀ n, a n ∈ convexHull ℝ (range f)) ∧ Tendsto a atTop (𝓝 g) := by
  apply mem_closure_iff_seq_limit.mp
  by_contra h
  obtain ⟨L, c, hc, hg⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range f)).closure isClosed_closure h
  exact hg.not_ge (le_of_tendsto' (hw L) fun n =>
    (hc _ (subset_closure (subset_convexHull ℝ _ ⟨n, rfl⟩))).le)

private theorem bound_of_inMeasure {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p B : ℝ} {f : ℕ → X → E} {g : X → E}
    (hf : ∀ n, LpBound p μ (f n) B) (h : TendstoInMeasure μ f atTop g) :
    LpBound p μ g B := by
  have hb := eLpNorm_le_of_tendstoInMeasure
    (p := exponent p) (C := ENNReal.ofReal B)
    (Eventually.of_forall fun n => by
      rw [← ofReal_lpNorm (hf n).1]
      exact ENNReal.ofReal_le_ofReal (hf n).2)
    h (fun n => (hf n).1.aestronglyMeasurable)
  have hmem : MemLp g (exponent p) μ := hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  have hB : 0 ≤ B := (lpNorm_nonneg (f := f 0)).trans (hf 0).2
  simpa only [normLp, ← toReal_eLpNorm, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

private theorem normLp_lower {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hf : MemLp f (exponent p) μ) :
    normLp q μ f ≤ (μ univ ^ (1 / q - 1 / p)).toReal * normLp p μ f := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hp₀ : 0 < p := hq₀.trans_le hqp
  have hpow : 0 ≤ 1 / q - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq₀ hqp)
  have hfinite : μ univ ^ (1 / q - 1 / p) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ univ)
  have hexp : exponent q ≤ exponent p := ENNReal.ofReal_le_ofReal hqp
  have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    hexp hf.aestronglyMeasurable
  have hpt : (exponent p).toReal = p := ENNReal.toReal_ofReal hp₀.le
  have hqt : (exponent q).toReal = q := ENNReal.toReal_ofReal hq₀.le
  rw [hpt, hqt] at hnorm
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hfinite) hnorm
  simpa only [normLp, ← toReal_eLpNorm, ENNReal.toReal_mul, mul_comm] using hreal

private theorem convex_bound_tangent {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure X) (p B : ℝ) (hp : 1 ≤ exponent p) (N : X → Vec J) :
    Convex ℝ {g : Lp (Vec (I × J)) 2 μ | LpBound p μ g B ∧
      ∀ᵐ x ∂μ, ∀ i : I, inner ℝ (vec fun j => g x (i, j)) (N x) = 0} := by
  intro f hf g hg a b ha hb hab
  obtain ⟨hf, hft⟩ := hf
  obtain ⟨hg, hgt⟩ := hg
  have heq : ⇑(a • f + b • g) =ᵐ[μ] a • ⇑f + b • ⇑g :=
    (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul _ _).add (Lp.coeFn_smul _ _))
  refine ⟨⟨((hf.1.const_smul a).add (hg.1.const_smul b)).ae_eq heq.symm, ?_⟩, ?_⟩
  · change lpNorm _ _ μ ≤ B
    have hn : lpNorm (⇑(a • f + b • g)) (exponent p) μ =
        lpNorm (a • ⇑f + b • ⇑g) (exponent p) μ := by
      simpa only [toReal_eLpNorm] using
        congrArg ENNReal.toReal (eLpNorm_congr_ae (p := exponent p) heq)
    rw [hn]
    calc
      _ ≤ lpNorm (a • ⇑f) (exponent p) μ + lpNorm (b • ⇑g) (exponent p) μ :=
        lpNorm_add_le (hf.1.const_smul a) hp
      _ ≤ a * B + b * B := by
        simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left hf.2 ha) (mul_le_mul_of_nonneg_left hg.2 hb)
      _ = B := by rw [← add_mul, hab, one_mul]
  · filter_upwards [heq, hft, hgt] with x hx hfx hgx i
    have hrow : (vec fun j => (a • f + b • g) x (i, j)) =
        a • (vec fun j => f x (i, j)) + b • (vec fun j => g x (i, j)) := by
      rw [hx]
      ext j
      rfl
    rw [hrow, inner_add_left, real_inner_smul_left, real_inner_smul_left, hfx, hgx]
    simp

private theorem finite_surface {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    IsFiniteMeasure (surface Ω) := by
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨R, hR, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hupper⟩ := DomainSurfaceBall.proof Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 R :=
    (ae_restrict_mem isClosed_frontier.measurableSet :
      ∀ᵐ x ∂surface Ω, x ∈ boundary Ω).mono fun _ hx _ => hsub hx
  exact ⟨(measure_mono_ae hcover).trans_lt
    ((hupper Ω.interior Ω.normal hclass 0 R hR).trans_lt ENNReal.ofReal_lt_top)⟩

private theorem ae_boundary {d : ℕ} (Ω : Domain d) : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem contOn_memLp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Domain d) [IsFiniteMeasure (surface Ω)] {f : Point d → E}
    (hf : ContinuousOn f (boundary Ω)) (p : ℝ≥0∞) : MemLp f p (surface Ω) := by
  have hc : IsCompact (boundary Ω) :=
    Ω.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := (hc.image_of_continuousOn hf).isBounded.exists_norm_le
  have hm : MemLp f ⊤ (surface Ω) :=
    memLp_top_of_bound (hf.aestronglyMeasurable isClosed_frontier.measurableSet) C
      ((ae_boundary Ω).mono fun x hx => hC _ ⟨x, hx, rfl⟩)
  exact hm.mono_exponent le_top

private def projection {d : ℕ} (n : Point d) : Point d →L[ℝ] Point d :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n

private theorem inner_proj_normal {d : ℕ} {n : Point d} (hn : ‖n‖ = 1) (v : Point d) :
    inner ℝ (project n v) n = 0 := by
  simp [project, inner_sub_left, real_inner_smul_left, hn,
    real_inner_comm v n]

private theorem tangent_row_project {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Domain d) (v : Point d → Vec ι) (x : Point d) (i : ι) (w : Point d) :
    inner ℝ (row (dataClassicalTangent Ω v x) i) w = fderiv ℝ v x (project (Ω.normal x) w) i := by
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).comp
    ((fderiv ℝ v x).comp (projection (Ω.normal x)))
  have hs : (∑ j, w j • basis j) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, basis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  have h1 : inner ℝ (row (dataClassicalTangent Ω v x) i) w = L w := by
    rw [← hs, map_sum]
    simp only [inner_sum, map_smul, real_inner_smul_right, smul_eq_mul]
    congr with j
    rw [show inner ℝ (row (dataClassicalTangent Ω v x) i) (basis j) =
        row (dataClassicalTangent Ω v x) i j by
      simp [basis, EuclideanSpace.inner_single_right]]
    rfl
  rw [h1]
  rfl

private theorem tangent_row_normal {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Domain d) (v : Point d → Vec ι) {x : Point d} (hx : x ∈ boundary Ω)
    (i : ι) : inner ℝ (row (dataClassicalTangent Ω v x) i) (Ω.normal x) = 0 := by
  obtain ⟨r, _, _, hr⟩ := Ω.definingFunction
  have hn := (hr x hx).2.1
  rw [tangent_row_project, show project (Ω.normal x) (Ω.normal x) = 0 by simp [project, hn]]
  simp

private theorem pair_integral {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {f w : X → E}
    {F W : Lp E 2 μ} (hf : ⇑F =ᵐ[μ] f) (hw : ⇑W =ᵐ[μ] w) :
    Integrable (fun x => inner ℝ (f x) (w x)) μ ∧
      (∫ x, inner ℝ (f x) (w x) ∂μ) = innerSL ℝ W F := by
  have hae : (fun x => inner ℝ (F x) (W x)) =ᵐ[μ] fun x => inner ℝ (f x) (w x) := by
    filter_upwards [hf, hw] with x hfx hwx
    rw [hfx, hwx]
  refine ⟨(L2.integrable_inner F W).congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  exact (L2.inner_def F W).symm.trans (real_inner_comm W F)

private theorem surface_tests {d : ℕ} (Ω : Domain d) {Y : Point d → Point d}
    (hY : ContDiff ℝ ∞ Y) :
    SmoothNear (boundary Ω) (tangentField Ω Y) ∧
    ContinuousOn (surfaceDiv Ω (tangentField Ω Y)) (boundary Ω) ∧
    ∀ x ∈ boundary Ω, inner ℝ (tangentField Ω Y x) (Ω.normal x) = 0 := by
  obtain ⟨U, hU, hsub, hn⟩ := Ω.smoothNormal
  have hX : ContDiffOn ℝ ∞ (tangentField Ω Y) U :=
    hY.contDiffOn.sub ((hn.inner ℝ hY.contDiffOn).smul hn)
  refine ⟨⟨U, hU, hsub, hX⟩, ?_, ?_⟩
  · apply ContinuousOn.mono _ hsub
    unfold surfaceDiv derivCoord
    apply continuousOn_finsetSum
    intro i _
    have hP : ContinuousOn (fun x => project (Ω.normal x) (basis i)) U :=
      continuousOn_const.sub ((hn.continuousOn.inner (𝕜 := ℝ) (continuousOn_const (c := basis i))).smul hn.continuousOn)
    exact hP.inner ((hX.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  · intro x hx
    obtain ⟨r, _, _, hr⟩ := Ω.definingFunction
    exact inner_proj_normal (hr x hx).2.1 (Y x)

private theorem scalar_smooth_near {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Domain d) {v : Point d → Vec ι} (hv : SmoothNear (boundary Ω) v) (a : ι) :
    SmoothNear (boundary Ω) (fun x => v x a) := by
  obtain ⟨U, hU, hsub, hs⟩ := hv
  refine ⟨U, hU, hsub, ?_⟩
  change ContDiffOn ℝ ∞ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) a) ∘ v) U
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) a).contDiff.comp_contDiffOn hs

private theorem scalar_derivative {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Domain d) {v : Point d → Vec ι} (hv : SmoothNear (boundary Ω) v)
    (a : ι) {x : Point d} (hx : x ∈ boundary Ω) (w : Point d) :
    fderiv ℝ (fun y => v y a) x w = fderiv ℝ v x w a := by
  obtain ⟨U, hU, hsub, hs⟩ := hv
  have hv' := (hs.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by simp)
  exact DFunLike.congr_fun
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) a).hasFDerivAt.comp x hv'.hasFDerivAt).fderiv) w

private def rowTest {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (w : Point d) : Vec (ι × Fin d) :=
  vec fun (a, j) => if a = i then w j else 0

private theorem continuous_rowTest {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) : Continuous (rowTest (d := d) i) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  rintro ⟨a, j⟩
  by_cases h : a = i
  · simpa [h] using PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j
  · simpa [h] using (continuous_const : Continuous fun _ : Point d => (0 : ℝ))

private theorem inner_rowTest {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Vec (ι × Fin d)) (i : ι) (w : Point d) :
    inner ℝ g (rowTest i w) = inner ℝ (row g i) w := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, rowTest, row, vec]

private theorem surface_green_limit (hGreen : SurfaceGreen.Stmt) {d : ℕ} (Ω : Domain d)
    (hd : 2 ≤ d) [IsFiniteMeasure (surface Ω)] {ι : Type*} [Fintype ι]
    {u : Point d → Vec ι} {v : ℕ → Point d → Vec ι} (hv : ∀ j, SmoothNear (boundary Ω) (v j))
    {U : Lp (Vec ι) 2 (surface Ω)} {V : ℕ → Lp (Vec ι) 2 (surface Ω)}
    (hU : ⇑U =ᵐ[surface Ω] u) (hV : ∀ j, ⇑(V j) =ᵐ[surface Ω] v j)
    (hvU : Tendsto V atTop (𝓝 U))
    {G : Lp (Vec (ι × Fin d)) 2 (surface Ω)} {D : ℕ → Lp (Vec (ι × Fin d)) 2 (surface Ω)}
    (hD : ∀ j, ⇑(D j) =ᵐ[surface Ω] dataClassicalTangent Ω (v j))
    {j : ℕ → ℕ} (hj : StrictMono j)
    (hDG : ∀ L : Lp (Vec (ι × Fin d)) 2 (surface Ω) →L[ℝ] ℝ,
      Tendsto (fun n => L (D (j n))) atTop (𝓝 (L G)))
    (i : ι) (Y : Point d → Point d) (hY : ContDiff ℝ ∞ Y) :
    Integrable (fun x => u x i * surfaceDiv Ω (tangentField Ω Y) x) (surface Ω) ∧
    Integrable (fun x => inner ℝ (row (G x) i) (tangentField Ω Y x)) (surface Ω) ∧
    (∫ x, u x i * surfaceDiv Ω (tangentField Ω Y) x ∂surface Ω) =
      -(∫ x, inner ℝ (row (G x) i) (tangentField Ω Y x) ∂surface Ω) := by
  classical
  obtain ⟨hsX, hcdiv, htX⟩ := surface_tests Ω hY
  let X := tangentField Ω Y
  have hcX : ContinuousOn X (boundary Ω) := by
    obtain ⟨W, _, hsub, hcont⟩ := hsX
    exact hcont.continuousOn.mono hsub
  let w := fun x => surfaceDiv Ω X x • EuclideanSpace.single i (1 : ℝ)
  let z := fun x => rowTest i (X x)
  have hw : MemLp w 2 (surface Ω) := contOn_memLp Ω (hcdiv.smul continuousOn_const) 2
  have hz : MemLp z 2 (surface Ω) := contOn_memLp Ω ((continuous_rowTest i).comp_continuousOn hcX) 2
  let W := hw.toLp w
  let Z := hz.toLp z
  have wpoint (x : Point d) (e : Vec ι) :
      inner ℝ e (w x) = e i * surfaceDiv Ω X x := by
    simp [w, real_inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
  have zpoint (x : Point d) (e : Vec (ι × Fin d)) :
      inner ℝ e (z x) = inner ℝ (row e i) (X x) := inner_rowTest _ _ _
  have hu := pair_integral hU hw.coeFn_toLp
  have hg := pair_integral (EventuallyEq.rfl (f := ⇑G)) hz.coeFn_toLp
  simp only [wpoint] at hu
  simp only [zpoint] at hg
  refine ⟨hu.1, hg.1, ?_⟩
  have hident (n : ℕ) : innerSL ℝ W (V n) = -innerSL ℝ Z (D n) := by
    have hval := (pair_integral (hV n) hw.coeFn_toLp).2
    have hgrad := (pair_integral (hD n) hz.coeFn_toLp).2
    simp only [wpoint] at hval
    simp only [zpoint] at hgrad
    rw [← hval, ← hgrad]
    have hid : (fun x => inner ℝ (row (dataClassicalTangent Ω (v n) x) i) (X x))
        =ᵐ[surface Ω] fun x => fderiv ℝ (fun y => v n y i) x (X x) := by
      filter_upwards [ae_boundary Ω] with x hx
      have ht := htX x hx
      have hp : project (Ω.normal x) (X x) = X x := by
        rw [project, real_inner_comm (X x) (Ω.normal x), ht, zero_smul, sub_zero]
      rw [tangent_row_project, hp, scalar_derivative Ω (hv n) i hx]
    rw [integral_congr_ae hid]
    exact (hGreen Ω hd (fun x => v n x i) X (scalar_smooth_near Ω (hv n) i) hsX htX).2.2
  rw [hu.2, hg.2]
  have hl := ((innerSL ℝ W).continuous.tendsto U).comp (hvU.comp hj.tendsto_atTop)
  exact tendsto_nhds_unique (hl.congr fun n => hident (j n)) ((hDG (innerSL ℝ Z)).neg)

/-- Close the surface Green identity under strong convergence of the values and
a uniform bound for the first derivatives. -/
public theorem DataWeakFromSmooth.of_inputs (hGreen : SurfaceGreen.Stmt) :
    DataWeakFromSmooth.Stmt := by
  classical
  intro d Ω hd ι _ p B hp hB u v hv hb hdiff hconv
  let μ := surface Ω
  let : IsFiniteMeasure μ := finite_surface Ω hd
  have he2 : exponent 2 = 2 := by norm_num [exponent]
  have hep : (2 : ℝ≥0∞) ≤ exponent p := he2 ▸ ENNReal.ofReal_le_ofReal hp
  have hv2 (n : ℕ) : MemLp (v n) 2 μ := (hb n).1.1.mono_exponent hep
  have hD2 (n : ℕ) : MemLp (dataClassicalTangent Ω (v n)) 2 μ := (hb n).2.1.mono_exponent hep
  have hu2 : MemLp u 2 μ := by
    convert (hv2 0).sub (hdiff 0) using 1
    ext x
    exact (sub_sub_cancel _ _).symm
  let V n := (hv2 n).toLp (v n)
  let U := hu2.toLp u
  let D n := (hD2 n).toLp (dataClassicalTangent Ω (v n))
  have hvU : Tendsto V atTop (𝓝 U) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv2 u hu2).2
    apply (ENNReal.tendsto_toReal_iff (fun n => (hdiff n).eLpNorm_ne_top)
      ENNReal.zero_ne_top).1
    simpa only [← toReal_eLpNorm, ← he2, ENNReal.toReal_zero, normLp] using hconv
  have huv := TendstoInMeasure.congr (fun n => (hv2 n).coeFn_toLp) hu2.coeFn_toLp
    (tendstoInMeasure_of_tendsto_Lp hvU)
  have hu := bound_of_inMeasure (fun n => (hb n).1) huv
  have hDn n : ‖D n‖ ≤ (μ univ ^ (1 / (2 : ℝ) - 1 / p)).toReal * B := by
    rw [Lp.norm_toLp]
    simpa only [normLp, ← toReal_eLpNorm, he2] using
      (normLp_lower (by norm_num) hp (hb n).2.1).trans
        (mul_le_mul_of_nonneg_left (hb n).2.2 ENNReal.toReal_nonneg)
  obtain ⟨G, j, hj, hG⟩ := hilbert_subsequence D hDn
  obtain ⟨a, ha, haG⟩ := strong_approximation hG
  let S := {g : Lp (Vec (ι × Fin d)) 2 μ | LpBound p μ g B ∧
    ∀ᵐ x ∂μ, ∀ i : ι, inner ℝ (row (g x) i) (Ω.normal x) = 0}
  have hS : Convex ℝ S := convex_bound_tangent μ p B ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hep)
    Ω.normal
  have hDa (n : ℕ) : D n ∈ S := by
    have he := (hD2 n).coeFn_toLp
    refine ⟨⟨(hb n).2.1.ae_eq he.symm, ?_⟩, ?_⟩
    · have hn := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := exponent p) he)
      change (eLpNorm (⇑(D n)) (exponent p) μ).toReal ≤ B
      exact hn.le.trans (hb n).2.2
    · filter_upwards [ae_boundary Ω, he] with x hx hxe i
      rw [hxe]
      exact tangent_row_normal Ω (v n) hx i
  have haS n : a n ∈ S := convexHull_min (by rintro _ ⟨k, rfl⟩; exact hDa (j k)) hS (ha n)
  have hconvG := tendstoInMeasure_of_tendsto_Lp haG
  have hGp := bound_of_inMeasure (fun n => (haS n).1) hconvG
  obtain ⟨k, _, hk⟩ := hconvG.exists_seq_tendsto_ae
  have hta : ∀ᵐ x ∂μ, ∀ n i, inner ℝ (row (a n x) i) (Ω.normal x) = 0 :=
    ae_all_iff.2 fun n => (haS n).2
  have htG : ∀ᵐ x ∂μ, ∀ i, inner ℝ (row (G x) i) (Ω.normal x) = 0 := by
    filter_upwards [hk, hta] with x hx hax i
    have hc : Continuous (fun g : Vec (ι × Fin d) => inner ℝ (row g i) (Ω.normal x)) := by
      simp only [← inner_rowTest]
      exact continuous_id.inner continuous_const
    have hlim := (hc.tendsto (G x)).comp hx
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hax (k n) i).symm)
  refine ⟨hu.1, G, ⟨hu2.integrable (by norm_num), (Lp.memLp G).integrable (by norm_num),
    htG, ?_⟩, hGp.1, ?_⟩
  · exact surface_green_limit hGreen Ω hd hv hu2.coeFn_toLp (fun n => (hv2 n).coeFn_toLp)
      hvU (fun n => (hD2 n).coeFn_toLp) hj hG
  · simpa only [two_mul] using add_le_add hu.2 hGp.2

end BoundaryLayers
