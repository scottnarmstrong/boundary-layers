/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.FlatRegularity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Weak coordinate calculus for the flat patch argument in PROOF §1.3.
See AKMP L962–968 and SZ16 L983–1011. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.NormalJets

variable {q d m : ℕ}
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A test supported in the open set where the integration by parts holds. -/
@[expose] public def Test (U : Set (Point d)) (v : Point d → E) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

/-- A single weak coordinate identity with the integrability tracked separately. -/
@[expose] public def Weak (U : Set (Point d)) (i : Fin d) (u g : Point d → E) : Prop :=
  ∀ v, Test U v →
    (∫ x in U, inner ℝ (u x) (derivCoord i v x)) =
      -(∫ x in U, inner ℝ (g x) (v x))

public theorem Test.deriv {U : Set (Point d)} {v : Point d → E} (hv : Test U v)
    (i : Fin d) : Test U (derivCoord i v) :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.fderiv_apply ℝ (basis i),
    (tsupport_fderiv_apply_subset (f := v) ℝ (basis i)).trans hv.2.2⟩

public theorem Test.memLp {U : Set (Point d)} {v : Point d → E} (hv : Test U v)
    (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ] : MemLp v 2 μ :=
  hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

public theorem pairing_integrable {μ : Measure (Point d)} {u v : Point d → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (u x) (v x)) μ := by
  apply (L2.integrable_inner (hu.toLp u) (hv.toLp v)).congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

@[expose] public def rowMap (i : Fin d) : Vec (Fin d × Fin m) →L[ℝ] Value m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun α : Fin m => PiLp.proj 2 (fun _ : Fin d × Fin m => ℝ) (i, α)

public theorem rowMap_apply (i : Fin d) (v : Vec (Fin d × Fin m)) :
    rowMap i v = vec (fun α => v (i, α)) := rfl

public theorem rowMap_norm (i : Fin d) (v : Vec (Fin d × Fin m)) : ‖rowMap i v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ α, v (i, α) ^ 2) ≤ ∑ j, ∑ α, v (j, α) ^ 2
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun α _ => sq_nonneg (v (j, α)))
    (Finset.mem_univ i)

public theorem row_memLp {μ : Measure (Point d)} {W : FluxField d m}
    (hW : MemLp W 2 μ) (i : Fin d) : MemLp (fluxRow W i) 2 μ :=
  (rowMap i).comp_memLp' hW

public theorem weak_coord {U : Set (Point d)} {u : Field d m} {W : FluxField d m}
    (hu : HasWeakGradientOn U u W) (i : Fin d) : Weak U i u (fluxRow W i) :=
  fun v hv => (hu.2.2 i v ⟨hv.1, hv.2.1, fun _ => hv.2.2⟩).2.2

public theorem weak_gradient {U : Set (Point d)} {u : Field d m} {W : FluxField d m}
    (hu : MemLp u 2 (volume.restrict U)) (hW : MemLp W 2 (volume.restrict U))
    (h : ∀ i, Weak U i u (fluxRow W i)) : HasWeakGradientOn U u W := by
  refine ⟨hu, hW, fun i v hv => ?_⟩
  have ht : Test U v := ⟨hv.1, hv.2.1, hv.2.2 rfl⟩
  exact ⟨pairing_integrable hu ((ht.deriv i).memLp _),
    pairing_integrable (row_memLp hW i) (ht.memLp _), h i v ht⟩

public theorem deriv_comm {v : Point d → E} (hv : ContDiff ℝ ∞ v)
    (i j : Fin d) : derivCoord i (derivCoord j v) = derivCoord j (derivCoord i v) := by
  funext x
  have h := hv.contDiffAt (x := x)
  have hd := (hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have happ (a : Fin d) : fderiv ℝ (derivCoord a v) x =
      (ContinuousLinearMap.apply ℝ E (basis a)).comp (fderiv ℝ (fderiv ℝ v) x) :=
    ((ContinuousLinearMap.apply ℝ E (basis a)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  unfold derivCoord
  change fderiv ℝ (derivCoord j v) x (basis i) = fderiv ℝ (derivCoord i v) x (basis j)
  rw [happ j, happ i]
  exact h.isSymmSndFDerivAt (by simp) (basis i) (basis j)

public theorem Weak.comm {U : Set (Point d)} {i j : Fin d}
    {u ui uj gij : Point d → E}
    (hi : Weak U i u ui) (hj : Weak U j u uj) (hij : Weak U j ui gij) :
    Weak U i uj gij := by
  intro v hv
  have hl := hi (derivCoord j v) (hv.deriv j)
  have hr := hj (derivCoord i v) (hv.deriv i)
  rw [deriv_comm hv.1 i j, hr, neg_inj] at hl
  rw [hl, hij v hv]

public theorem Test.of_support {U : Set (Point d)} {v : Point d → E}
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ U)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) : Test U v := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hc, hs⟩
  by_cases hx : x ∈ U
  · exact hv x hx
  · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun ht => hx (hs ht))

public theorem Weak.congr {U : Set (Point d)} {i : Fin d} {u v g h : Point d → E}
    (hw : Weak U i u g) (hu : u =ᵐ[volume.restrict U] v)
    (hg : g =ᵐ[volume.restrict U] h) : Weak U i v h := by
  intro φ hφ
  calc
    _ = ∫ x in U, inner ℝ (u x) (derivCoord i φ x) :=
      integral_congr_ae (hu.symm.mono fun x hx => by rw [hx])
    _ = -(∫ x in U, inner ℝ (g x) (φ x)) := hw φ hφ
    _ = _ := congrArg Neg.neg (integral_congr_ae (hg.mono fun x hx => congrArg (fun z => inner ℝ z (φ x)) hx))

public theorem Weak.add {U : Set (Point d)} {i : Fin d} {u v g h : Point d → E}
    (hu : MemLp u 2 (volume.restrict U)) (hv : MemLp v 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) (hh : MemLp h 2 (volume.restrict U))
    (h₁ : Weak U i u g) (h₂ : Weak U i v h) : Weak U i (u + v) (g + h) := by
  intro φ hφ
  simp only [Pi.add_apply, inner_add_left]
  rw [integral_add (pairing_integrable hu ((hφ.deriv i).memLp _))
      (pairing_integrable hv ((hφ.deriv i).memLp _)),
    integral_add (pairing_integrable hg (hφ.memLp _)) (pairing_integrable hh (hφ.memLp _)),
    h₁ φ hφ, h₂ φ hφ, neg_add]

public theorem operator_memLp {U : Set (Point d)} (hU : MeasurableSet U)
    {A : Point d → E →L[ℝ] F} (hA : ContinuousOn A U) {B : ℝ}
    (hB : ∀ x ∈ U, ‖A x‖ ≤ B) {u : Point d → E} (hu : MemLp u 2 (volume.restrict U)) :
    MemLp (fun x => A x (u x)) 2 (volume.restrict U) := by
  have hm : AEStronglyMeasurable A (volume.restrict U) := hA.aestronglyMeasurable hU
  apply hu.of_le_mul (c := B)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hm.prodMk hu.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem hU] with x hx
  exact (A x).le_of_opNorm_le (hB x hx) _

section Adjoint

variable [CompleteSpace E] [CompleteSpace F]

local notation "adj" => (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F))

private def adjointMap : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun := adj
  map_add' := (adj).map_add
  map_smul' r a := by simp
  cont := (adj).continuous

public theorem operator_test {U : Set (Point d)} (hU : IsOpen U)
    {A : Point d → E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A U)
    {v : Point d → F} (hv : Test U v) :
    Test U (fun x => adj (A x) (v x)) := by
  have hs : tsupport (fun x => adj (A x) (v x)) ⊆ tsupport v :=
    closure_mono fun x hx h => hx (by simp [h])
  refine Test.of_support (hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans hv.2.2) fun x hx => ?_
  exact ((adjointMap (E := E) (F := F)).contDiff.contDiffAt.comp x
    (hA.contDiffAt (hU.mem_nhds hx))).clm_apply hv.1.contDiffAt

public theorem operator_test_deriv {A : Point d → E →L[ℝ] F} {v : Point d → F}
    {x : Point d} (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    derivCoord i (fun y => adj (A y) (v y)) x =
      adj (A x) (derivCoord i v x) + adj (derivCoord i A x) (v x) := by
  let L : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) := adjointMap
  have h := L.hasFDerivAt.comp x hA.hasFDerivAt
  exact congrArg (fun f : Point d →L[ℝ] E => f (basis i)) (h.clm_apply hv.hasFDerivAt).fderiv

public theorem Weak.operate {U : Set (Point d)} (hU : IsOpen U) {i : Fin d}
    {u g : Point d → E} {A : Point d → E →L[ℝ] F}
    (hA : ContDiffOn ℝ ∞ A U) (hw : Weak U i u g)
    (hu : MemLp (fun x => A x (u x)) 2 (volume.restrict U))
    (hg : MemLp (fun x => A x (g x)) 2 (volume.restrict U))
    (hAu : MemLp (fun x => derivCoord i A x (u x)) 2 (volume.restrict U)) :
    Weak U i (fun x => A x (u x)) (fun x => A x (g x) + derivCoord i A x (u x)) := by
  intro v hv
  have ht := hw _ (operator_test hU hA hv)
  have hL := integral_congr_ae (μ := volume.restrict U) (f := fun x =>
      inner ℝ (u x) (derivCoord i (fun y => adj (A y) (v y)) x)) (g := fun x =>
      inner ℝ (A x (u x)) (derivCoord i v x) + inner ℝ (derivCoord i A x (u x)) (v x)) <| by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [operator_test_deriv ((hA.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (hv.1.differentiable (by simp) x), inner_add_right]
    simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [hL, integral_add (pairing_integrable hu ((hv.deriv i).memLp _))
    (pairing_integrable hAu (hv.memLp _))] at ht
  simp only [ContinuousLinearMap.adjoint_inner_right] at ht
  simp only [inner_add_left]
  rw [integral_add (pairing_integrable hg (hv.memLp _)) (pairing_integrable hAu (hv.memLp _))]
  linarith only [ht]

end Adjoint

public theorem flat_open (flat : Bool) : IsOpen (flatRegion q flat) := by
  cases flat
  · exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).continuous
  · exact isOpen_univ

private def cutoff (q n : ℕ) (x : Point (q + 1)) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * x (Fin.last q) - 1)

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff q n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).contDiff).sub contDiff_const)

private theorem cutoff_tangent (n : ℕ) (a : Fin (q + 1)) (ha : a ≠ Fin.last q)
    (x : Point (q + 1)) : derivCoord a (cutoff q n) x = 0 := by
  let L : Point (q + 1) →L[ℝ] ℝ := ((n : ℝ) + 1) • EuclideanSpace.proj (Fin.last q)
  have hL : HasFDerivAt (fun y => L y - 1) L x := L.hasFDerivAt.sub_const _
  have hh := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (L x - 1)).hasDerivAt.comp_hasFDerivAt x hL
  change fderiv ℝ (Real.smoothTransition ∘ fun y => L y - 1) x (basis a) = 0
  rw [hh.fderiv]
  simp [L, basis, Ne.symm ha]

private theorem cutoff_test {R : ℝ} {v : Point (q + 1) → E}
    (hv : Test (Metric.ball 0 R) v) (n : ℕ) :
    Test (flatRegion q false ∩ Metric.ball 0 R) (fun x => cutoff q n x • v x) := by
  change Test _ (cutoff q n • v)
  refine ⟨(cutoff_smooth n).smul hv.1, hv.2.1.smul_left, subset_inter ?_
    ((tsupport_smul_subset_right _ _).trans hv.2.2)⟩
  let S : Set (Point (q + 1)) := {x | 1 ≤ ((n : ℝ) + 1) * x (Fin.last q)}
  have hS : IsClosed S := isClosed_le continuous_const
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).continuous)
  apply (closure_minimal (s := Function.support (cutoff q n • v)) ?_ hS).trans
  · intro x hx
    change 1 ≤ ((n : ℝ) + 1) * x (Fin.last q) at hx
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hx) (by positivity)
  · intro x hx
    by_contra h
    apply hx
    change cutoff q n x • v x = 0
    have h' : ((n : ℝ) + 1) * x (Fin.last q) ≤ 1 := le_of_not_ge h
    rw [cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'), zero_smul]

private theorem cutoff_limit {R : ℝ} {g : Point (q + 1) → ℝ}
    (hg : Integrable g (volume.restrict (flatRegion q false ∩ Metric.ball 0 R))) :
    Tendsto (fun n => ∫ x in flatRegion q false ∩ Metric.ball 0 R, cutoff q n x * g x)
      atTop (𝓝 (∫ x in flatRegion q false ∩ Metric.ball 0 R, g x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · exact fun n => (cutoff_smooth n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact hg.norm
  · intro n
    exact .of_forall fun x => by
      rw [cutoff, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards [ae_restrict_mem ((flat_open false).inter Metric.isOpen_ball).measurableSet] with x hx
    have hpos : 0 < x (Fin.last q) := hx.1
    have h := ((tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const'
      hpos).eventually_ge_atTop (2 : ℝ)
    refine tendsto_const_nhds.congr' (h.mono fun n hn => ?_)
    change g x = Real.smoothTransition (((n : ℝ) + 1) * x (Fin.last q) - 1) * g x
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- Tangential integration by parts with free tests on the physical face. -/
public theorem Weak.flat_test {flat : Bool} {R : ℝ} {a : Fin (q + 1)}
    {u g v : Point (q + 1) → E} (ha : FlatShift q flat a)
    (hu : MemLp u 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hg : MemLp g 2 (volume.restrict (flatRegion q flat ∩ Metric.ball 0 R)))
    (hw : Weak (flatRegion q flat ∩ Metric.ball 0 R) a u g)
    (hv : Test (Metric.ball 0 R) v) :
    (∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (u x) (derivCoord a v x)) =
      -(∫ x in flatRegion q flat ∩ Metric.ball 0 R, inner ℝ (g x) (v x)) := by
  cases flat
  · have han : a ≠ Fin.last q := ha.resolve_left Bool.false_ne_true
    have hleft := cutoff_limit (pairing_integrable hu ((hv.deriv a).memLp _))
    have hright := cutoff_limit (pairing_integrable hg (hv.memLp _))
    apply tendsto_nhds_unique hleft
    apply hright.neg.congr
    intro n
    have h := hw _ (cutoff_test hv n)
    have hd (x : Point (q + 1)) :
        derivCoord a (fun y => cutoff q n y • v y) x = cutoff q n x • derivCoord a v x := by
      change fderiv ℝ (cutoff q n • v) x (basis a) = _
      rw [fderiv_smul ((cutoff_smooth n).differentiable (by simp) x)
        (hv.1.differentiable (by simp) x)]
      change cutoff q n x • derivCoord a v x + derivCoord a (cutoff q n) x • v x = _
      rw [cutoff_tangent n a han, zero_smul, add_zero]
    simpa only [hd, real_inner_smul_right] using h.symm
  · exact hw v ⟨hv.1, hv.2.1, subset_inter (subset_univ _) hv.2.2⟩

@[expose] public def stack (u : Fin d → Field d m) : FluxField d m :=
  fun x => vec fun (i, α) => u i x α

@[simp] public theorem row_stack (u : Fin d → Field d m) (j : Fin d) :
    fluxRow (stack u) j = u j := by
  funext x
  ext α
  rfl

public theorem stack_memLp {μ : Measure (Point d)} {u : Fin d → Field d m}
    (hu : ∀ i, MemLp (u i) 2 μ) :
    MemLp (stack u) 2 μ ∧ normLp 2 μ (stack u) ≤ ∑ i, normLp 2 μ (u i) := by
  have hm : AEMeasurable (fun x (i : Fin d × Fin m) => u i.1 x i.2) μ := by
    apply AEMeasurable.of_eval
    intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i.2).continuous.measurable.comp_aemeasurable
      (hu i.1).aemeasurable
  have hs : AEStronglyMeasurable (stack u) μ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d × Fin m => ℝ)).measurable.comp_aemeasurable
      hm).aestronglyMeasurable
  let g : Fin d → Point d → ℝ := fun i x => ‖u i x‖
  have hg (i : Fin d) : MemLp (g i) 2 μ := (hu i).norm
  have hsum : MemLp (∑ i, g i) 2 μ := by
    rw [show (∑ i, g i) = (fun x => ∑ i, g i x) by funext x; rw [Finset.sum_apply]]
    exact memLp_finsetSum Finset.univ (fun i _ => hg i)
  have hb : ∀ x, ‖stack u x‖ ≤ (∑ i, g i) x := by
    intro x
    rw [Finset.sum_apply]
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    change (∑ i, ∑ α, u i x α ^ 2) ≤ (∑ i, ‖u i x‖) ^ 2
    simp_rw [← EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg (u i x)
  refine ⟨hsum.mono' hs (.of_forall hb), ?_⟩
  rw [normLp, show exponent 2 = 2 by norm_num [exponent]]
  refine (lpNorm_mono_real hsum hb).trans ?_
  simpa only [g, lpNorm_norm, (hu _).aestronglyMeasurable, normLp,
    show exponent 2 = 2 by norm_num [exponent]] using
    (lpNorm_sum_le (s := Finset.univ) (fun i _ => hg i) (by norm_num))

public theorem row_deriv {v : Point d → Vec (Fin d × Fin m)} (hv : ContDiff ℝ ∞ v)
    (i j : Fin d) : fluxRow (derivCoord i v) j = derivCoord i (fluxRow v j) := by
  funext x
  have h := (rowMap j (m := m)).hasFDerivAt.comp x
    (hv.differentiable (by simp) x).hasFDerivAt
  change rowMap j (fderiv ℝ v x (basis i)) = fderiv ℝ (rowMap j ∘ v) x (basis i)
  rw [h.fderiv]
  rfl

public theorem row_test {U : Set (Point d)} {v : FluxField d m} (hv : Test U v)
    (j : Fin d) : Test U (fluxRow v j) := by
  have hs : tsupport (fluxRow v j) ⊆ tsupport v :=
    closure_mono fun x hx h => hx (show rowMap j (v x) = 0 by rw [h, map_zero])
  exact ⟨(rowMap j).contDiff.comp hv.1, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hv.2.2⟩

public theorem rows_inner (v w : Vec (Fin d × Fin m)) :
    inner ℝ v w = ∑ j, inner ℝ (rowMap j v) (rowMap j w) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, rowMap_apply]
  rfl

public theorem row_pair_integral {μ : Measure (Point d)} {u v : FluxField d m}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, inner ℝ (u x) (v x) ∂μ) =
      ∑ j, ∫ x, inner ℝ (fluxRow u j x) (fluxRow v j x) ∂μ := by
  simp only [rows_inner]
  exact integral_finsetSum _ fun i _ => pairing_integrable (row_memLp hu i) (row_memLp hv i)

public theorem weak_rows {U : Set (Point d)} {a : Fin d} {u g : FluxField d m}
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h : ∀ j, Weak U a (fluxRow u j) (fluxRow g j)) : Weak U a u g := by
  intro v hv
  rw [row_pair_integral hu ((hv.deriv a).memLp _), row_pair_integral hg (hv.memLp _),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [row_deriv hv.1]
  exact h j _ (row_test hv j)

end BoundaryLayers.NormalJets
