/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Rate
public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Cell.Potentials
public import BoundaryLayers.Statements.Found.Density
public import BoundaryLayers.Statements.Found.Surface
public import BoundaryLayers.Statements.Found.Trace
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.CoerciveGradientSpaceSolve.EnergySolve
import BoundaryLayers.Proofs.Lip.Cutoff.Coefficient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The common-load cutoff expansion of PROOF §2.1.
The collar estimate follows the use in SLN L2872–2888. The skew sign is
the convention of SZ16 L3510–3524 and SLN L1956–1964. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}
private theorem smoothAt_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point d)} {f : Point d → E} (hf : SmoothNear S f) {x : Point d} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hSU, hf⟩ := hf
  exact hf.contDiffAt (hU.mem_nhds (hSU hx))
private theorem smooth_derivCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (derivCoord i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
private theorem mixed_coord {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (x : Point d)
    (i j : Fin d) : derivCoord j (derivCoord i φ) x = derivCoord i (derivCoord j φ) x := by
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (k : Fin d) : fderiv ℝ (derivCoord k φ) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip (basis k) := by
    change fderiv ℝ (fun y => fderiv ℝ φ y (basis k)) x = _
    rw [fderiv_clm_apply hd (differentiableAt_const (basis k))]
    ext1 v
    simp
  change fderiv ℝ (derivCoord i φ) x (basis j) =
    fderiv ℝ (derivCoord j φ) x (basis i)
  rw [he i, he j]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (basis j) (basis i)
private theorem skew_hessian (Φ : Fin d → Fin d → Field d m)
    (hskew : ∀ j i, Φ j i = -Φ i j) {φ : Field d m} (hφ : ContDiff ℝ ∞ φ)
    (x y : Point d) (a : ℝ) :
    (∑ j, ∑ i, inner ℝ (Φ j i y) (a • derivCoord j (derivCoord i φ) x)) = 0 := by
  let s (j i : Fin d) := inner ℝ (Φ j i y) (a • derivCoord j (derivCoord i φ) x)
  change (∑ j, ∑ i, s j i) = 0
  have hp (j i : Fin d) : s j i = -s i j := by
    dsimp [s]
    rw [hskew j i, Pi.neg_apply, inner_neg_left, mixed_coord hφ x i j]
  have hs : (∑ j, ∑ i, s j i) = -(∑ j, ∑ i, s j i) := by
    conv_lhs => rw [Finset.sum_comm]
    calc
      _ = ∑ i, ∑ j, -s i j := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hp j i
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith
private theorem compact_derivCoord {φ : Field d m} (hφc : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (derivCoord i φ) := by
  apply hφc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra hn
  exact hx (by unfold derivCoord; rw [fderiv_of_notMem_tsupport ℝ hn]; rfl)
private theorem skew_product (Φ : Fin d → Fin d → Field d m)
    (hskew : ∀ j i, Φ j i = -Φ i j) {φ : Field d m} (hφ : ContDiff ℝ ∞ φ)
    {a : Point d → ℝ} (ha : ContDiff ℝ ∞ a) (x y : Point d) :
    (∑ j, ∑ i, inner ℝ (Φ j i y) (derivCoord j (fun t => a t • derivCoord i φ t) x)) =
      ∑ i, inner ℝ (∑ j, derivCoord j a x • Φ j i y) (derivCoord i φ x) := by
  have hprod (j i : Fin d) :
      derivCoord j (fun t => a t • derivCoord i φ t) x =
        derivCoord j a x • derivCoord i φ x + a x • derivCoord j (derivCoord i φ) x := by
    change fderiv ℝ (a • derivCoord i φ) x (basis j) = _
    rw [fderiv_smul (ha.differentiable (by simp) x)
      ((smooth_derivCoord hφ i).differentiable (by simp) x)]
    simp [derivCoord, add_comm]
  simp_rw [hprod, inner_add_right, Finset.sum_add_distrib]
  rw [skew_hessian Φ hskew hφ, add_zero, Finset.sum_comm]
  simp only [sum_inner, real_inner_smul_right, real_inner_smul_left]
private def defectPair (b : Fin d → Field d m) (a : Point d → ℝ) (φ : Field d m)
    (ε : ℝ) (x : Point d) : ℝ :=
  ∑ i, inner ℝ (a x • b i (ε⁻¹ • x)) (derivCoord i φ x)
private def potentialPair (Φ : Fin d → Fin d → Field d m) (a : Point d → ℝ) (φ : Field d m)
    (ε : ℝ) (x : Point d) : ℝ :=
  ∑ i, inner ℝ (∑ j, derivCoord j a x • Φ j i (ε⁻¹ • x)) (derivCoord i φ x)
private theorem skew_pair_global
    (b : Fin d → Field d m) (Φ : Fin d → Fin d → Field d m)
    (hΦ : ∀ j i, TorusSmooth (Φ j i)) (hskew : ∀ j i, Φ j i = -Φ i j)
    (hdiv : ∀ i, cellDiv (fun j => Φ j i) = b i)
    (a : Point d → ℝ) (ha : ContDiff ℝ ∞ a)
    {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (defectPair b a φ ε) ∧ Integrable (potentialPair Φ a φ ε) ∧
      (∫ x, defectPair b a φ ε x) = -ε * ∫ x, potentialPair Φ a φ ε x := by
  let W (i : Fin d) : Field d m := a • derivCoord i φ
  have hW (i : Fin d) : ContDiff ℝ ∞ (W i) ∧ HasCompactSupport (W i) := by
    exact ⟨ha.smul (smooth_derivCoord hφ i), (compact_derivCoord hφc i).smul_left⟩
  let f (x : Point d) := ∑ i, inner ℝ (b i (0 + ε⁻¹ • x)) (W i x)
  let g (x : Point d) := ∑ j, ∑ i, inner ℝ (Φ j i (0 + ε⁻¹ • x)) (derivCoord j (W i) x)
  have hb : Integrable f ∧ Integrable g ∧ (∫ x, f x) = -ε * ∫ x, g x := by
    exact CellRescaledDivPairing.proof d m b Φ hΦ hdiv W hW ε 0 hε
  have hf' (x : Point d) : f x = defectPair b a φ ε x := by
    simp only [f, W, Pi.smul_apply', defectPair, zero_add, real_inner_smul_right,
      real_inner_smul_left]
  have hg' (x : Point d) : g x = potentialPair Φ a φ ε x := by
    change (∑ j, ∑ i, inner ℝ (Φ j i (0 + ε⁻¹ • x)) (derivCoord j (W i) x)) = _
    rw [zero_add]
    exact skew_product Φ hskew hφ ha x (ε⁻¹ • x)
  refine ⟨hb.1.congr (Eventually.of_forall hf'), hb.2.1.congr (Eventually.of_forall hg'), ?_⟩
  exact (integral_congr_ae (Eventually.of_forall hf')).symm.trans
    (hb.2.2.trans (congrArg (-ε * ·) (integral_congr_ae (Eventually.of_forall hg'))))
private theorem skew_pair_on {D : Set (Point d)}
    {b : Fin d → Field d m} {Φ : Fin d → Fin d → Field d m}
    {a : Point d → ℝ} {φ : Field d m} {ε : ℝ}
    (ha0 : ∀ x ∉ D, a =ᶠ[𝓝 x] 0)
    (hf : Integrable (defectPair b a φ ε)) (hg : Integrable (potentialPair Φ a φ ε))
    (he : (∫ x, defectPair b a φ ε x) = -ε * ∫ x, potentialPair Φ a φ ε x) :
    Integrable (defectPair b a φ ε) (volume.restrict D) ∧
    Integrable (potentialPair Φ a φ ε) (volume.restrict D) ∧
    (∫ x in D, defectPair b a φ ε x) = -ε * ∫ x in D, potentialPair Φ a φ ε x := by
  have hz (x : Point d) (hx : x ∉ D) : fderiv ℝ a x = 0 :=
    ((ha0 x hx).fderiv_eq (𝕜 := ℝ)).trans (by simp)
  have hfb : (∫ x in D, defectPair b a φ ε x) = ∫ x, defectPair b a φ ε x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [defectPair, show a x = 0 from (ha0 x hx).eq_of_nhds])
  have hgb : (∫ x in D, potentialPair Φ a φ ε x) = ∫ x, potentialPair Φ a φ ε x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [potentialPair, derivCoord, hz x hx])
  exact ⟨hf.restrict, hg.restrict, hfb.trans (he.trans (congrArg (-ε * ·) hgb.symm))⟩
private theorem cutoff_zero_extension {D : Set (Point d)} (hD : IsOpen D)
    {ζ : Point d → ℝ} {r : ℝ} (hr : 0 < r)
    (hζ : EqOn ζ 0 (boundaryStrip D r)) (W : FluxField d m) :
    ∀ x ∉ D, D.indicator (fun y => ζ y • W y) =ᶠ[𝓝 x] 0 := by
  intro x hx
  by_cases he : x ∈ closure D
  · have hb : x ∈ frontier D := by
      simpa only [frontier, hD.interior_eq, Set.mem_sdiff] using And.intro he hx
    have hn : {y | Metric.infEDist y (frontier D) < ENNReal.ofReal r} ∈ 𝓝 x :=
      (isOpen_lt Metric.continuous_infEDist continuous_const).mem_nhds
        (by simpa [Metric.infEDist_zero_of_mem hb] using ENNReal.ofReal_pos.mpr hr)
    filter_upwards [hn] with y hy
    by_cases h : y ∈ D
    · simp [indicator_of_mem h, show ζ y = 0 from hζ ⟨h, hy⟩]
    · exact indicator_of_notMem h _
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with y hy
    exact indicator_of_notMem (fun h => hy (subset_closure h)) _
private def gradCoordinates (d m : ℕ) :
    (Point d →L[ℝ] Value m) →L[ℝ] Vec (Fin d × Fin m) where
  toFun L := vec fun i => L (basis i.1) i.2
  map_add' _ _ := WithLp.ofLp_injective 2 rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.2).comp
      (continuous_id.clm_apply continuous_const))
private theorem grad_smooth_near {u : Field d m} {S : Set (Point d)} (hu : SmoothNear S u) :
    SmoothNear S (gradVec u) := by
  obtain ⟨U, hU, hSU, hu⟩ := hu
  exact ⟨U, hU, hSU, (gradCoordinates d m).contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hU (m := ∞) (by simp))⟩
private theorem grad_fderiv_bound {v : Field d m} {x : Point d} (hv : ContDiffAt ℝ ∞ v x) :
    ‖fderiv ℝ (gradVec v) x‖ ≤ ‖gradCoordinates d m‖ * ‖hessian v x‖ := by
  change ‖fderiv ℝ ((gradCoordinates d m) ∘ fderiv ℝ v) x‖ ≤ _
  rw [((gradCoordinates d m).hasFDerivAt.comp x
    ((hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv]
  simpa only [hessian, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] using
    (ContinuousLinearMap.opNorm_comp_le (gradCoordinates d m) (fderiv ℝ (fderiv ℝ v) x))
private theorem smooth_aemeasurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (Point d)} (hD : IsOpen D) {f : Point d → E}
    (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) :
    AEStronglyMeasurable f (volume.restrict D) := by
  have hc : ContinuousOn f D := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  exact hc.aestronglyMeasurable hD.measurableSet
private theorem l2_dom {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure X} {f : X → E} {g : X → F} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ C * lpNorm g 2 μ := by
  refine ⟨hg.of_le_mul hf h, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h 2)
private theorem l2_dom_add {X E F G : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure X} {f : X → E}
    {g : X → F} {h : X → G} {C K : ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖ + K * ‖h x‖) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ C * lpNorm g 2 μ + K * lpNorm h 2 μ := by
  let p : X → ℝ := C • fun x => ‖g x‖
  let q : X → ℝ := K • fun x => ‖h x‖
  have hp : MemLp p 2 μ := hg.norm.const_smul C
  have hq : MemLp q 2 μ := hh.norm.const_smul K
  have he : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 * ‖(p + q) x‖ := hb.mono fun x hx =>
    by simpa [p, q, abs_of_nonneg (add_nonneg (mul_nonneg hC (norm_nonneg (g x)))
      (mul_nonneg hK (norm_nonneg (h x))))] using hx
  obtain ⟨hm, hn⟩ := l2_dom hf (hp.add hq) zero_le_one he
  refine ⟨hm, (hn.trans_eq (one_mul _)).trans ((lpNorm_add_le hp (by norm_num)).trans_eq ?_)⟩
  simp [p, q, lpNorm_const_smul, Real.norm_of_nonneg hC, Real.norm_of_nonneg hK,
    hg.aestronglyMeasurable, hh.aestronglyMeasurable]
private theorem cutoff_fields {D : Set (Point d)} (hD : IsOpen D) {ζ : Point d → ℝ}
    {r ε L : ℝ} (hr : 0 < r) (hε : 0 < ε) (hL : 0 ≤ L)
    (hζ : SmoothNear (closure D) ζ)
    (h01 : ∀ x ∈ D, 0 ≤ ζ x ∧ ζ x ≤ 1 ∧ ε * ‖fderiv ℝ ζ x‖ ≤ L)
    (h0 : EqOn ζ 0 (boundaryStrip D r)) (h1 : EqOn ζ 1 (D \ boundaryStrip D (2 * r)))
    {v : Field d m} (hv : SmoothNear (closure D) v)
    (hW : MemLp (gradVec v) 2 (volume.restrict D))
    (hH : MemLp (hessian v) 2 (volume.restrict D)) :
    let W := gradVec v
    let a := D.indicator (fun x => ζ x • W x)
    let e := fun x => ε • fderiv ℝ a x
    let T := boundaryStrip D (3 * r)
    let μ := volume.restrict D
    ContDiff ℝ ∞ a ∧ (∀ x ∉ D, a =ᶠ[𝓝 x] 0) ∧
    MemLp a 2 μ ∧ lpNorm a 2 μ ≤ lpNorm W 2 μ ∧
    MemLp (W - a) 2 μ ∧ lpNorm (W - a) 2 μ ≤ lpNorm W 2 (volume.restrict T) ∧
    MemLp e 2 μ ∧ lpNorm e 2 μ ≤
      ε * ‖gradCoordinates d m‖ * lpNorm (hessian v) 2 μ + L * lpNorm W 2 (volume.restrict T) := by
  intro W a e T μ
  have hw := grad_smooth_near hv
  have ha_in (x : Point d) (hx : x ∈ D) : a =ᶠ[𝓝 x] ζ • W :=
    mem_of_superset (hD.mem_nhds hx) (fun y hy => indicator_of_mem hy _)
  have ha_out := cutoff_zero_extension hD hr h0 W
  have ha : ContDiff ℝ ∞ a := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ D
    · exact ((smoothAt_of_near hζ (subset_closure hx)).smul
        (smoothAt_of_near hw (subset_closure hx))).congr_of_eventuallyEq (ha_in x hx)
    · exact (contDiffAt_const (c := (0 : Vec (Fin d × Fin m)))).congr_of_eventuallyEq
        (ha_out x hx)
  have hT : IsOpen T := hD.inter (isOpen_lt Metric.continuous_infEDist continuous_const)
  have hTv : μ.restrict T = volume.restrict T :=
    (Measure.restrict_restrict hT.measurableSet).trans (congrArg _ (inter_eq_left.mpr inter_subset_left))
  have hi := hW.indicator hT.measurableSet
  have hn : lpNorm (T.indicator W) 2 μ = lpNorm W 2 (volume.restrict T) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hT.measurableSet, hTv]
  have hOne (x : Point d) (hx : x ∈ D) (hxt : x ∉ T) : ζ =ᶠ[𝓝 x] 1 := by
    have hd : ENNReal.ofReal (2 * r) < Metric.infEDist x (frontier D) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * r)).2 (by linarith) |>.trans_le
        (le_of_not_gt (fun hh => hxt ⟨hx, hh⟩))
    filter_upwards [hD.mem_nhds hx,
      (isOpen_lt continuous_const Metric.continuous_infEDist).mem_nhds hd] with y hy hd'
    exact h1 ⟨hy, fun h => (not_lt_of_ge hd'.le) h.2⟩
  have ha_bound := l2_dom (ha.continuous.aestronglyMeasurable (μ := μ)) hW zero_le_one
    ((ae_restrict_mem hD.measurableSet).mono fun x hx => by
      change ‖a x‖ ≤ 1 * ‖W x‖
      rw [(ha_in x hx).eq_of_nhds]
      change ‖ζ x • W x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (h01 x hx).1, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h01 x hx).2.1)
  have hr_bound := l2_dom (hW.aestronglyMeasurable.sub ha.continuous.aestronglyMeasurable)
    hi zero_le_one ((ae_restrict_mem hD.measurableSet).mono fun x hx => by
      change ‖W x - a x‖ ≤ 1 * ‖T.indicator W x‖
      rw [(ha_in x hx).eq_of_nhds]
      change ‖W x - ζ x • W x‖ ≤ _
      rw [
        show W x - ζ x • W x = (1 - ζ x) • W x by rw [sub_smul, one_smul], norm_smul]
      have hz := h01 x hx
      by_cases ht : x ∈ T
      · rw [indicator_of_mem ht, Real.norm_of_nonneg (sub_nonneg.mpr hz.2.1), one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hz.1])
      · simp [(hOne x hx ht).eq_of_nhds, indicator_of_notMem ht])
  have he_bound (x : Point d) (hx : x ∈ D) :
      ‖e x‖ ≤ (ε * ‖gradCoordinates d m‖) * ‖hessian v x‖ + L * ‖T.indicator W x‖ := by
    have hz := smoothAt_of_near hζ (subset_closure hx)
    have hwx := smoothAt_of_near hw (subset_closure hx)
    have hdζ : ε * ‖fderiv ℝ ζ x‖ * ‖W x‖ ≤ L * ‖T.indicator W x‖ := by
      by_cases ht : x ∈ T
      · rw [indicator_of_mem ht]
        exact mul_le_mul_of_nonneg_right (h01 x hx).2.2 (norm_nonneg _)
      · have hz0 : fderiv ℝ ζ x = 0 := (hOne x hx ht).fderiv_eq.trans (by simp)
        rw [hz0, norm_zero, mul_zero, zero_mul]
        exact mul_nonneg hL (norm_nonneg _)
    have hop := grad_fderiv_bound (smoothAt_of_near hv (subset_closure hx))
    change ‖ε • fderiv ℝ a x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hε.le, (ha_in x hx).fderiv_eq,
      fderiv_smul (hz.differentiableAt (by simp)) (hwx.differentiableAt (by simp))]
    calc
      _ ≤ ε * (‖ζ x • fderiv ℝ W x‖ + ‖(fderiv ℝ ζ x).smulRight (W x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hε.le
      _ ≤ _ := by
        rw [mul_add]
        apply add_le_add
        · rw [norm_smul, Real.norm_of_nonneg (h01 x hx).1, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (norm_nonneg _) (h01 x hx).2.1).trans hop) hε.le
        · exact (mul_le_mul_of_nonneg_left (le_of_eq (ContinuousLinearMap.norm_smulRight_apply _ _)) hε.le).trans
            (by rwa [← mul_assoc])
  have hed := l2_dom_add
    ((ha.continuous_fderiv (by simp)).const_smul ε).aestronglyMeasurable hH hi
    (by positivity : 0 ≤ ε * ‖gradCoordinates d m‖) hL
    ((ae_restrict_mem hD.measurableSet).mono he_bound)
  have hrn : lpNorm (W - a) 2 μ ≤ 1 * lpNorm (T.indicator W) 2 μ := hr_bound.2
  have hen : lpNorm e 2 μ ≤
      ε * ‖gradCoordinates d m‖ * lpNorm (hessian v) 2 μ + L * lpNorm (T.indicator W) 2 μ := hed.2
  exact ⟨ha, ha_out, ha_bound.1, by simpa using ha_bound.2, hr_bound.1,
    by simpa only [one_mul, hn] using hrn, hed.1, hn ▸ hen⟩
private theorem basis_norm (i : Fin d) : ‖basis i‖ = 1 := by
  simp [basis]
private def rows (R : Fin d → Value m) : Vec (Fin d × Fin m) :=
  vec fun p => R p.1 p.2
private def tensorMap (A : Tensor d m) : Vec (Fin d × Fin m) →L[ℝ] Vec (Fin d × Fin m) where
  toFun ξ := vec fun p => ∑ q : Fin d × Fin m, A p.1 q.1 p.2 q.2 * ξ q
  map_add' ξ η := by
    apply WithLp.ofLp_injective 2
    funext p
    exact Finset.sum_congr rfl (fun _ _ => mul_add _ _ _) |>.trans (Finset.sum_add_distrib)
  map_smul' a ξ := by
    apply WithLp.ofLp_injective 2
    funext p
    change (∑ q : Fin d × Fin m, A p.1 q.1 p.2 q.2 * (a * ξ q)) =
      a * ∑ q : Fin d × Fin m, A p.1 q.1 p.2 q.2 * ξ q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    continuous_finsetSum _ fun q _ => continuous_const.mul (PiLp.continuous_apply 2 _ q))
private theorem tensorMap_apply (A : Coeff d m) (W : FluxField d m) (x : Point d) :
    tensorMap (A x) (W x) = actOnGradient A W x := by
  apply WithLp.ofLp_injective 2
  funext p
  exact Fintype.sum_prod_type _
private theorem norm_vec_bound {ι : Type*} [Fintype ι] (v : Vec ι) (K : ℝ)
    (h : ∀ i, ‖v i‖ ≤ K) : ‖v‖ ≤ (Fintype.card ι : ℝ) * K := by
  let b := EuclideanSpace.basisFun ι ℝ
  calc
    ‖v‖ = ‖∑ i, v i • b i‖ := congrArg norm (b.sum_repr v).symm
    _ ≤ ∑ i, ‖v i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, K := Finset.sum_le_sum fun i _ => by
      simpa [norm_smul, b.orthonormal.norm_eq_one i] using h i
    _ = _ := by simp
private abbrev count (d m : ℕ) : ℝ := (d : ℝ) * m
private theorem tensorMap_coord (A : Tensor d m) (v : Vec (Fin d × Fin m)) (p : Fin d × Fin m) :
    tensorMap A v p = ∑ q : Fin d × Fin m, A p.1 q.1 p.2 q.2 * v q := rfl
private theorem tensor_bound {A : Tensor d m} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j α β, ‖A i j α β‖ ≤ M) (v : Vec (Fin d × Fin m)) :
    ‖tensorMap A v‖ ≤ count d m ^ 2 * M * ‖v‖ := by
  refine (norm_vec_bound _ (count d m * (M * ‖v‖)) fun p => ?_).trans_eq (by simp; ring)
  change ‖∑ q : Fin d × Fin m, A p.1 q.1 p.2 q.2 * v q‖ ≤ _
  calc
    _ ≤ ∑ q : Fin d × Fin m, ‖A p.1 q.1 p.2 q.2 * v q‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Fin d × Fin m, M * ‖v‖ := by
      apply Finset.sum_le_sum
      intro q _
      rw [norm_mul]
      exact mul_le_mul (hA ..) (PiLp.norm_apply_le v q) (norm_nonneg _) hM
    _ = _ := by simp
private theorem tensor_smooth {A : Coeff d m} {W : FluxField d m} {x : Point d}
    (hA : ∀ i j α β, ContDiffAt ℝ ∞ (fun y => A y i j α β) x)
    (hW : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun y => tensorMap (A y) (W y)) x := by
  apply PiLp.contDiff_toLp.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro p
  exact ContDiffAt.sum fun q _ => (hA p.1 q.1 p.2 q.2).mul
    ((contDiff_piLp_apply (i := q) 2).contDiffAt.comp x hW)
private theorem rows_contDiff {R : Fin d → Field d m} (hR : ∀ i, ContDiff ℝ ∞ (R i)) :
    ContDiff ℝ ∞ (fun x => rows (fun i => R i x)) :=
  PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun p =>
    (contDiff_piLp_apply (i := p.2) 2).comp (hR p.1))
private theorem rows_norm {R : Fin d → Value m} {K : ℝ} (hR : ∀ i, ‖R i‖ ≤ K) :
    ‖rows R‖ ≤ count d m * K :=
  by
    have he (p : Fin d × Fin m) : ‖rows R p‖ ≤ K :=
      (PiLp.norm_apply_le (R p.1) p.2).trans (hR p.1)
    simpa using norm_vec_bound (rows R) K he
private theorem rows_inner (R : Fin d → Value m) (φ : Field d m) (x : Point d) :
    inner ℝ (rows R) (gradVec φ x) = ∑ i, inner ℝ (R i) (derivCoord i φ x) := by
  simp only [rows, gradVec, vec, PiLp.inner_apply, Fintype.sum_prod_type]
private theorem coord_deriv (a : FluxField d m) (p : Fin d × Fin m) (j : Fin d) (x : Point d)
    (ha : DifferentiableAt ℝ a x) :
    derivCoord j (fun y => a y p) x = fderiv ℝ a x (basis j) p := by
  change fderiv ℝ ((PiLp.proj 2 _ p : _ →L[ℝ] ℝ) ∘ a) x (basis j) = _
  exact congrFun (congrArg DFunLike.coe
    (((PiLp.proj 2 _ p : _ →L[ℝ] ℝ).hasFDerivAt.comp x ha.hasFDerivAt).fderiv)) (basis j)
private theorem affine_coord (k j : Fin d) (β γ : Fin m) (x : Point d) :
    derivCoord j (affine k β) x γ = (if k = j then 1 else 0) * (if β = γ then 1 else 0) := by
  change fderiv ℝ (fun y : Point d => (PiLp.proj 2 _ k : _ →L[ℝ] ℝ) y • basis β) x
    (basis j) γ = _
  rw [fderiv_smul_const (PiLp.proj 2 (fun _ : Fin d => ℝ) k).differentiableAt]
  have hp : fderiv ℝ (fun y : Point d => (PiLp.proj 2 _ k : _ →L[ℝ] ℝ) y) x =
      PiLp.proj 2 _ k := (PiLp.proj 2 _ k).fderiv
  rw [hp]
  by_cases h : k = j <;> simp [basis, h, eq_comm]
private theorem defect_entry {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (x : Point d) (i k : Fin d) (α β : Fin m) :
    fluxDefect A H χ i k β x α =
      A x i k α β +
        (∑ q : Fin d × Fin m, A x i q.1 α q.2 * derivCoord q.1 (χ k β) x q.2) -
      H i k α β := by
  have ha : DifferentiableAt ℝ (affine k β) x :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) k).differentiableAt.smul_const _
  have hχx := ((hχ k β).1.differentiable (by simp)) x
  have hs (j : Fin d) (γ : Fin m) :
      derivCoord j (fun y => affine k β y + χ k β y) x γ =
        derivCoord j (affine k β) x γ + derivCoord j (χ k β) x γ := by
    simp [derivCoord, fderiv_fun_add ha hχx]
  change (∑ j, ∑ γ, A x i j α γ *
    derivCoord j (fun y => affine k β y + χ k β y) x γ) - H i k α β = _
  simp only [hs, mul_add, Finset.sum_add_distrib, affine_coord, Fintype.sum_prod_type]
  congr 2
  simp [mul_ite]
private theorem tensor_diff_bound {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) {M K B : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x i j α β, ‖A x i j α β‖ ≤ M)
    (hχd : ∀ j k β x, ‖derivCoord j (χ k β) x‖ ≤ K)
    (hb : ∀ i k β x, ‖fluxDefect A H χ i k β x‖ ≤ B)
    (x : Point d) (i k : Fin d) (α β : Fin m) :
    ‖H i k α β - A x i k α β‖ ≤ count d m * (M * K) + B := by
  rw [show H i k α β - A x i k α β =
      (∑ q : Fin d × Fin m, A x i q.1 α q.2 * derivCoord q.1 (χ k β) x q.2) -
      fluxDefect A H χ i k β x α by rw [defect_entry hχ]; ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((PiLp.norm_apply_le _ _).trans (hb i k β x)))
  calc
    _ ≤ ∑ q : Fin d × Fin m, ‖A x i q.1 α q.2 * derivCoord q.1 (χ k β) x q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Fin d × Fin m, M * K := by
      apply Finset.sum_le_sum
      intro q _
      rw [norm_mul]
      exact mul_le_mul (hA ..) ((PiLp.norm_apply_le _ _).trans (hχd ..)) (norm_nonneg _) hM
    _ = _ := by simp
private def correction (χ : Corrector d m) (ε : ℝ) (a : FluxField d m) (x : Point d) : Value m :=
  ε • ∑ p : Fin d × Fin m, a x p • χ p.1 p.2 (ε⁻¹ • x)
private def slowRows (χ : Corrector d m) (ε : ℝ) (x : Point d)
    (e : Point d →L[ℝ] Vec (Fin d × Fin m)) (i : Fin d) : Value m :=
  ∑ p : Fin d × Fin m, e (basis i) p • χ p.1 p.2 (ε⁻¹ • x)
private def fastRows (χ : Corrector d m) (ε : ℝ) (x : Point d)
    (a : Vec (Fin d × Fin m)) (i : Fin d) : Value m :=
  ∑ p : Fin d × Fin m, a p • derivCoord i (χ p.1 p.2) (ε⁻¹ • x)
private def defectRows (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m) (ε : ℝ)
    (x : Point d) (a : Vec (Fin d × Fin m)) (i : Fin d) : Value m :=
  ∑ p : Fin d × Fin m, a p • fluxDefect A H χ i p.1 p.2 (ε⁻¹ • x)
private def potentialRows (Φ : FluxPotential d m) (ε : ℝ) (x : Point d)
    (e : Point d →L[ℝ] Vec (Fin d × Fin m)) (i : Fin d) : Value m :=
  ∑ p : Fin d × Fin m, ∑ j, e (basis j) p • Φ j i p.1 p.2 (ε⁻¹ • x)
private theorem correction_grad {χ : Corrector d m} {ε : ℝ} (hε : 0 < ε)
    {a : FluxField d m} (ha : ContDiff ℝ ∞ a)
    (hd : ∀ k β, ContDiff ℝ ∞ (χ k β)) (x : Point d) :
    gradVec (correction χ ε a) x =
      rows (slowRows χ ε x (ε • fderiv ℝ a x)) + rows (fastRows χ ε x (a x)) := by
  let L : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ _
  have hdil (p : Fin d × Fin m) : ContDiff ℝ ∞ (χ p.1 p.2 ∘ L) := (hd ..).comp L.contDiff
  have haC (p : Fin d × Fin m) : ContDiff ℝ ∞ (fun y => a y p) :=
    (contDiff_piLp_apply (i := p) 2).comp ha
  let term (p : Fin d × Fin m) : Field d m := (fun y => a y p) • (χ p.1 p.2 ∘ L)
  have hterm (p : Fin d × Fin m) : ContDiff ℝ ∞ (term p) := (haC p).smul (hdil p)
  have hsum : DifferentiableAt ℝ (fun y => ∑ p, term p y) x :=
    by
      have hs : ContDiff ℝ ∞ (fun y => ∑ p, term p y) := ContDiff.sum fun p _ => hterm p
      exact hs.differentiable (by simp) x
  have hder (i : Fin d) (p : Fin d × Fin m) :
      derivCoord i (term p) x = (fderiv ℝ a x (basis i) p) • χ p.1 p.2 (ε⁻¹ • x) +
        a x p • (ε⁻¹ • derivCoord i (χ p.1 p.2) (ε⁻¹ • x)) := by
    have H := fderiv_comp x (((hd p.1 p.2).differentiable (by simp)) (L x)) L.differentiableAt
    unfold term derivCoord
    rw [fderiv_smul (((haC p).differentiable (by simp)) x) (((hdil p).differentiable (by simp)) x), H]
    rw [← coord_deriv a p i x ((ha.differentiable (by simp)) _)]
    rw [L.fderiv]
    simp [derivCoord, L, add_comm]
  have hs (i : Fin d) : derivCoord i (correction χ ε a) x =
      slowRows χ ε x (ε • fderiv ℝ a x) i + fastRows χ ε x (a x) i := by
    change fderiv ℝ (ε • fun y => ∑ q, term q y) x (basis i) = _
    rw [fderiv_const_smul hsum, fderiv_fun_sum (fun q _ => ((hterm q).differentiable (by simp)) x)]
    simp only [smul_apply, sum_apply]
    change ε • (∑ q, derivCoord i (term q) x) = _
    simp only [hder, slowRows, fastRows, smul_apply, PiLp.smul_apply, Finset.sum_add_distrib,
      smul_add, Finset.smul_sum]
    congr 1
    · simp only [smul_smul, smul_eq_mul]
    · exact Finset.sum_congr rfl fun q _ => by
        rw [smul_smul (a x q), smul_smul, mul_left_comm, mul_inv_cancel₀ hε.ne', mul_one]
  apply WithLp.ofLp_injective 2
  funext p
  exact congrArg (fun w : Value m => w p.2) (hs p.1)
private theorem corrected_flux {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (ε : ℝ) (x : Point d) (a : Vec (Fin d × Fin m)) :
    tensorMap (A (ε⁻¹ • x)) (a + rows (fastRows χ ε x a)) =
      tensorMap H a + rows (defectRows A H χ ε x a) := by
  apply WithLp.ofLp_injective 2
  funext p
  change tensorMap (A (ε⁻¹ • x)) (a + rows (fastRows χ ε x a)) p =
    (tensorMap H a + rows (defectRows A H χ ε x a)) p
  simp only [PiLp.add_apply, tensorMap_coord, rows, vec, fastRows, defectRows, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  change (∑ q : Fin d × Fin m, A (ε⁻¹ • x) p.1 q.1 p.2 q.2 *
    (a q + ∑ k : Fin d × Fin m, a k * derivCoord q.1 (χ k.1 k.2) (ε⁻¹ • x) q.2)) =
    (∑ q : Fin d × Fin m, H p.1 q.1 p.2 q.2 * a q) +
      ∑ k : Fin d × Fin m, a k * fluxDefect A H χ p.1 k.1 k.2 (ε⁻¹ • x) p.2
  simp only [defect_entry hχ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have he : (∑ k : Fin d × Fin m, A (ε⁻¹ • x) p.1 k.1 p.2 k.2 *
      (a q * derivCoord k.1 (χ q.1 q.2) (ε⁻¹ • x) k.2)) =
      ∑ k : Fin d × Fin m, a q * (A (ε⁻¹ • x) p.1 k.1 p.2 k.2 *
        derivCoord k.1 (χ q.1 q.2) (ε⁻¹ • x) k.2) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  ring
private theorem sum_smul_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ι → ℝ} {v : ι → E} {B K : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ B) (hv : ∀ i, ‖v i‖ ≤ K) :
    ‖∑ i, a i • v i‖ ≤ (Fintype.card ι : ℝ) * (B * K) := by
  calc
    _ ≤ ∑ i, ‖a i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, B * K := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (ha i) (hv i) (norm_nonneg _) ((norm_nonneg _).trans (ha i))
    _ = _ := by simp
private theorem slope_bound (e : Point d →L[ℝ] Vec (Fin d × Fin m)) (i : Fin d)
    (p : Fin d × Fin m) : ‖e (basis i) p‖ ≤ ‖e‖ :=
  (PiLp.norm_apply_le _ _).trans (by simpa only [basis_norm, mul_one] using e.le_opNorm (basis i))
private theorem correction_norm {χ : Corrector d m} {K ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k β y, ‖χ k β y‖ ≤ K) (a : FluxField d m) (x : Point d) :
    ‖correction χ ε a x‖ ≤ (ε * count d m * K) * ‖a x‖ := by
  rw [correction, norm_smul, Real.norm_of_nonneg hε]
  exact (mul_le_mul_of_nonneg_left
    (sum_smul_bound (PiLp.norm_apply_le (a x)) (fun p => h p.1 p.2 _)) hε).trans_eq (by simp; ring)
private theorem slow_norm {χ : Corrector d m} {K : ℝ}
    (h : ∀ k β y, ‖χ k β y‖ ≤ K) (ε : ℝ) (x : Point d)
    (e : Point d →L[ℝ] Vec (Fin d × Fin m)) :
    ‖rows (slowRows χ ε x e)‖ ≤ (count d m ^ 2 * K) * ‖e‖ :=
  by
    have he (i : Fin d) : ‖slowRows χ ε x e i‖ ≤ count d m * (‖e‖ * K) := by
      simpa [slowRows] using (sum_smul_bound (slope_bound e i)
        (fun p : Fin d × Fin m => h p.1 p.2 (ε⁻¹ • x)))
    exact (rows_norm he).trans_eq (by ring)
private theorem fast_norm {χ : Corrector d m} {K : ℝ}
    (h : ∀ j k β y, ‖derivCoord j (χ k β) y‖ ≤ K) (ε : ℝ) (x : Point d)
    (a : Vec (Fin d × Fin m)) :
    ‖rows (fastRows χ ε x a)‖ ≤ (count d m ^ 2 * K) * ‖a‖ := by
  have he (i : Fin d) : ‖fastRows χ ε x a i‖ ≤ count d m * (‖a‖ * K) := by
    simpa [fastRows] using (sum_smul_bound (PiLp.norm_apply_le a)
      (fun p : Fin d × Fin m => h i p.1 p.2 (ε⁻¹ • x)))
  exact (rows_norm he).trans_eq (by ring)
private theorem potential_norm {Φ : FluxPotential d m} {P : ℝ}
    (h : ∀ j i k β y, ‖Φ j i k β y‖ ≤ P) (ε : ℝ) (x : Point d)
    (e : Point d →L[ℝ] Vec (Fin d × Fin m)) :
    ‖rows (potentialRows Φ ε x e)‖ ≤ (count d m ^ 2 * d * P) * ‖e‖ := by
  refine (rows_norm (K := count d m * (d * (‖e‖ * P))) (fun i => ?_)).trans_eq (by ring)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ =>
    sum_smul_bound (fun j => slope_bound e j p) (fun j => h j i p.1 p.2 _)).trans_eq (by simp))
private theorem skew_pair_rows {D : Set (Point d)} {A : Coeff d m} {H : Tensor d m}
    {χ : Corrector d m} {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ)
    {a : FluxField d m} (ha : ContDiff ℝ ∞ a) (ha0 : ∀ x ∉ D, a =ᶠ[𝓝 x] 0)
    {φ : Field d m} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    let b := fun x => inner ℝ (rows (defectRows A H χ ε x (a x))) (gradVec φ x)
    let g := fun x => inner ℝ (rows (potentialRows Φ ε x (ε • fderiv ℝ a x))) (gradVec φ x)
    Integrable b (volume.restrict D) ∧ Integrable g (volume.restrict D) ∧
      (∫ x in D, b x) = -(∫ x in D, g x) := by
  intro b g
  let P (p : Fin d × Fin m) := defectPair (fun i => fluxDefect A H χ i p.1 p.2)
    (fun x => a x p) φ ε
  let Q (p : Fin d × Fin m) := potentialPair (fun j i => Φ j i p.1 p.2)
    (fun x => a x p) φ ε
  have hp (p : Fin d × Fin m) :
      Integrable (P p) (volume.restrict D) ∧ Integrable (Q p) (volume.restrict D) ∧
      (∫ x in D, P p x) = -ε * ∫ x in D, Q p x := by
    have hsk := skew_pair_global (fun i => fluxDefect A H χ i p.1 p.2)
      (fun j i => Φ j i p.1 p.2) (fun j i => ⟨(hΦ.1 j i p.1 p.2).1, (hΦ.1 j i p.1 p.2).2.1⟩)
      (fun j i => (hΦ.1 j i p.1 p.2).2.2.2.2)
      (fun i => funext fun y => (hΦ.2 i p.1 p.2 y).symm)
      (fun x => a x p) ((contDiff_piLp_apply (i := p) 2).comp ha) hφ hφc hε
    exact skew_pair_on (fun x hx => (ha0 x hx).fun_comp (fun v : Vec (Fin d × Fin m) => v p))
      hsk.1 hsk.2.1 hsk.2.2
  have hb : b = fun x => ∑ p, P p x := by
    funext x
    simp only [b, P, rows_inner, defectRows, sum_inner, defectPair]
    exact Finset.sum_comm
  have hg : g = fun x => ε * ∑ p, Q p x := by
    funext x
    simp only [g, Q, rows_inner, potentialRows, smul_apply, PiLp.smul_apply,
      smul_eq_mul, mul_smul, sum_inner, real_inner_smul_left, potentialPair, Finset.mul_sum,
      coord_deriv _ _ _ _ ((ha.differentiable (by simp)) _)]
    rw [Finset.sum_comm]
  have hi := integrable_finsetSum Finset.univ (fun p _ => (hp p).1)
  have hj := integrable_finsetSum Finset.univ (fun p _ => (hp p).2.1)
  rw [hb, hg]
  refine ⟨hi, hj.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun p _ => (hp p).1),
    integral_finsetSum _ (fun p _ => (hp p).2.1), Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => (hp p).2.2.trans (by ring)
private theorem test_grad_lp {D : Set (Point d)} {φ : Field d m}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : MemLp (gradVec φ) 2 (volume.restrict D) := by
  apply Continuous.memLp_of_hasCompactSupport
  · exact (gradCoordinates d m).continuous.comp (hφ.continuous_fderiv (by simp))
  · apply hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    by_contra hn
    exact hx (show gradCoordinates d m (fderiv ℝ φ x) = 0 by
      rw [fderiv_of_notMem_tsupport ℝ hn, map_zero])
private theorem pair_l2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point d)} {F G : Point d → E} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => inner ℝ (F x) (G x)) μ ∧
    |∫ x, inner ℝ (F x) (G x) ∂μ| ≤ lpNorm F 2 μ * lpNorm G 2 μ := by
  have he := hF.coeFn_toLp.comp₂ (inner ℝ) hG.coeFn_toLp
  refine ⟨(L2.integrable_inner (hF.toLp F) (hG.toLp G)).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def]
  simpa only [Lp.norm_toLp, toReal_eLpNorm] using abs_real_inner_le_norm (hF.toLp F) (hG.toLp G)
private theorem grad_sub_on {D : Set (Point d)} (hD : IsOpen D)
    {u v : Field d m} (hu : SmoothNear (closure D) u) (hv : SmoothNear (closure D) v) :
    gradVec (u - v) =ᵐ[volume.restrict D] gradVec u - gradVec v := by
  refine (ae_restrict_mem hD.measurableSet).mono fun x hx => ?_
  change gradCoordinates d m (fderiv ℝ (u - v) x) =
    gradCoordinates d m (fderiv ℝ u x) - gradCoordinates d m (fderiv ℝ v x)
  rw [fderiv_sub ((smoothAt_of_near hu (subset_closure hx)).differentiableAt (by simp))
    ((smoothAt_of_near hv (subset_closure hx)).differentiableAt (by simp)), map_sub]
private theorem residual_energy {D : Set (Point d)} (hD : IsOpen D)
    {bc : BoundaryCondition} {A : Coeff d m} {ell M K : ℝ} (hA : Elliptic ell A)
    (hAs : SmoothCoeffNear (closure D) A) (hAb : ScaledCoeffBound 0 1 D M A)
    (hK : 0 ≤ K) {G F : FluxField d m}
    (hG : EnergyGradient bc D G) (hF : MemLp F 2 (volume.restrict D))
    (hFn : lpNorm F 2 (volume.restrict D) ≤ K)
    (hEq : ∀ φ, EnergyTest bc D φ →
      Integrable (gradientPair A G (gradVec φ)) (volume.restrict D) ∧
      (∫ x in D, gradientPair A G (gradVec φ) x) =
        ∫ x in D, inner ℝ (F x) (gradVec φ x)) :
    lpNorm G 2 (volume.restrict D) ≤ K / ell := by
  let load (φ : Field d m) := ∫ x in D, inner ℝ (F x) (gradVec φ x)
  have hload : BoundedEnergyLoad bc D load K := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v hu hv
      have he : gradVec (u + v) = gradVec u + gradVec v := by
        funext x
        change gradCoordinates d m (fderiv ℝ (u + v) x) =
          gradCoordinates d m (fderiv ℝ u x) + gradCoordinates d m (fderiv ℝ v x)
        rw [fderiv_add ((hu.1.differentiable (by simp)) x) ((hv.1.differentiable (by simp)) x), map_add]
      simp only [load, he, Pi.add_apply, inner_add_right]
      exact integral_add (pair_l2 hF (test_grad_lp hu.1 hu.2.1)).1
        (pair_l2 hF (test_grad_lp hv.1 hv.2.1)).1
    · intro c u hu
      have he : gradVec (c • u) = c • gradVec u := by
        funext x
        change gradCoordinates d m (fderiv ℝ (c • u) x) = c • gradCoordinates d m (fderiv ℝ u x)
        rw [fderiv_const_smul ((hu.1.differentiable (by simp)) x), map_smul]
      simp only [load, he, Pi.smul_apply, real_inner_smul_right, integral_const_mul]
    · intro φ hφ
      exact (pair_l2 hF (test_grad_lp hφ.1 hφ.2.1)).2.trans
        (by simpa [normLp, exponent] using mul_le_mul_of_nonneg_right hFn (lpNorm_nonneg (f := gradVec φ)))
  obtain ⟨V, _, hn, hu⟩ := EnergySolve.proof D bc A ell M K hD hA hK hAs hAb load hload
  have he := hu G ⟨hG, hEq⟩
  have hnorm : lpNorm G 2 (volume.restrict D) = lpNorm V 2 (volume.restrict D) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae he)
  rw [hnorm]
  simpa [normLp, exponent] using hn
private theorem tensor_sub (A H : Tensor d m) (w : Vec (Fin d × Fin m)) :
    tensorMap (H - A) w = tensorMap H w - tensorMap A w := by
  apply WithLp.ofLp_injective 2
  funext p
  change tensorMap (H - A) w p = (tensorMap H w - tensorMap A w) p
  simp only [PiLp.sub_apply, tensorMap_coord, Pi.sub_apply, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
private theorem residual_flux {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (ε : ℝ) (x : Point d) (U W a s : Vec (Fin d × Fin m)) :
    let T := A (ε⁻¹ • x)
    let G := U - W - (s + rows (fastRows χ ε x a))
    let R := tensorMap (H - T) (W - a) - tensorMap T s
    tensorMap T G = tensorMap T U - tensorMap H W + R - rows (defectRows A H χ ε x a) := by
  intro T G R
  have hc := corrected_flux hχ (H := H) ε x a
  change tensorMap T (a + rows (fastRows χ ε x a)) = _ at hc
  rw [map_add] at hc
  change tensorMap T (U - W - (s + rows (fastRows χ ε x a))) =
    tensorMap T U - tensorMap H W + (tensorMap (H - T) (W - a) - tensorMap T s) -
      rows (defectRows A H χ ε x a)
  rw [tensor_sub]
  simp only [map_add, map_sub]
  rw [eq_sub_of_add_eq' hc]
  abel
private theorem add_pair_residual {D : Set (Point d)} {A : Coeff d m} {H : Tensor d m}
    {χ : Corrector d m} {Φ : FluxPotential d m} (hΦ : HasFluxPotential A H χ Φ)
    {u v : Field d m} {bc : BoundaryCondition} {ℓ : Field d m → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hu : EnergyEquation bc D (oscillating A ε) ℓ (gradVec u))
    (hv : EnergyEquation bc D (fun _ => H) ℓ (gradVec v))
    {a G R : FluxField d m} (ha : ContDiff ℝ ∞ a) (ha0 : ∀ x ∉ D, a =ᶠ[𝓝 x] 0)
    (hR : MemLp R 2 (volume.restrict D))
    (hf : ∀ x, actOnGradient (oscillating A ε) G x =
      actOnGradient (oscillating A ε) (gradVec u) x - actOnGradient (fun _ => H) (gradVec v) x +
        R x - rows (defectRows A H χ ε x (a x))) :
    let P := fun x => rows (potentialRows Φ ε x (ε • fderiv ℝ a x))
    ∀ φ, EnergyTest bc D φ →
      Integrable (gradientPair (oscillating A ε) G (gradVec φ)) (volume.restrict D) ∧
      (∫ x in D, gradientPair (oscillating A ε) G (gradVec φ) x) =
        ∫ x in D, inner ℝ ((R + P) x) (gradVec φ x) := by
  intro P φ ht
  obtain ⟨hb, hp, hsk⟩ := skew_pair_rows hΦ ha ha0 ht.1 ht.2.1 hε
  obtain ⟨huI, huE⟩ := hu.2 φ ht
  obtain ⟨hvI, hvE⟩ := hv.2 φ ht
  have hRI := (pair_l2 hR (test_grad_lp ht.1 ht.2.1)).1
  have he : gradientPair (oscillating A ε) G (gradVec φ) =
      gradientPair (oscillating A ε) (gradVec u) (gradVec φ) -
        gradientPair (fun _ => H) (gradVec v) (gradVec φ) +
        (fun x => inner ℝ (R x) (gradVec φ x)) -
        fun x => inner ℝ (rows (defectRows A H χ ε x (a x))) (gradVec φ x) := by
    funext x
    simp only [gradientPair, hf, inner_sub_left, inner_add_left, Pi.add_apply, Pi.sub_apply]
  rw [he]
  refine ⟨((huI.sub hvI).add hRI).sub hb, ?_⟩
  have hi := integral_sub ((huI.sub hvI).add hRI) hb
  have hj := integral_add (huI.sub hvI) hRI
  have hk := integral_sub huI hvI
  simp only [Pi.add_apply, Pi.sub_apply] at hi hj hk ⊢
  rw [hi, hj, hk, huE, hvE, sub_self, zero_add, hsk]
  simp only [inner_add_left]
  exact (sub_neg_eq_add ..).trans (integral_add hRI hp).symm

/-- Uniform common-load rate, from the collar, strip, density and quantitative cell inputs. -/
public theorem LipCutoffRate.of_inputs (cutoff : CollarCutoff.Stmt) (strip : DomainStripL2.Stmt)
    (density : SmoothEnergyMembership.Stmt) (columns : CellCorrectorBounds.Stmt)
    (defects : CellFluxDefectBounds.Stmt) (potentials : CellFluxPotential.Stmt) :
    LipCutoffRate.Stmt := by
  intro d Ω hd m ell M hell hM
  obtain ⟨ρ, hρ, J, hJ, hcut⟩ := cutoff Ω hd
  obtain ⟨S, hS, hstrip⟩ := strip Ω hd
  obtain ⟨K, hK, hcolumns⟩ := columns d m 1 ell M hell hM
  obtain ⟨B0, hB0, hdefects⟩ := defects d m (d + 3) ell M hell hM
  obtain ⟨P, hP, hpot⟩ := potentials d m
  let κ := min ρ 1
  have hk : 0 < κ := lt_min hρ zero_lt_one
  have hk₁ : κ ≤ 1 := min_le_right .. 
  let L := J / κ
  let S0 := S * Real.sqrt (3 * κ) * max 1 ‖gradCoordinates d m‖
  let E0 := ‖gradCoordinates d m‖ + L * S0
  let A0 := count d m ^ 2 * M
  let D0 := count d m ^ 2 * (count d m * (M * K) + B0)
  let K0 := count d m ^ 2 * K
  let P0 := count d m ^ 2 * d * (P 0 * B0)
  let R0 := D0 * S0 + A0 * K0 * E0
  let G0 := (R0 + P0 * E0) / ell
  let C := 1 + L + count d m * K + G0 + A0 * G0 + R0
  have hL : 0 ≤ L := div_nonneg hJ.le hk.le
  have hS0 : 0 ≤ S0 := by dsimp [S0]; positivity
  have hE0 : 0 ≤ E0 := add_nonneg (norm_nonneg (gradCoordinates d m)) (mul_nonneg hL hS0)
  have hA0 : 0 ≤ A0 := mul_nonneg (sq_nonneg _) hM
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hK0 : 0 ≤ K0 := mul_nonneg (sq_nonneg _) hK.le
  have hp0 : 0 < P 0 * B0 := mul_pos (hP 0) hB0
  have hP0 : 0 ≤ P0 := by dsimp [P0]; positivity
  have hR0 : 0 ≤ R0 := add_nonneg (mul_nonneg hD0 hS0) (mul_nonneg (mul_nonneg hA0 hK0) hE0)
  have hG0 : 0 ≤ G0 := div_nonneg (add_nonneg hR0 (mul_nonneg hP0 hE0)) hell.le
  have hNK : 0 ≤ count d m * K := by positivity
  have hAG : 0 ≤ A0 * G0 := mul_nonneg hA0 hG0
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨κ, C, hk, hk₁, hC, ?_⟩
  intro A hA hAs hAb χ H hχ hH D n hclass ε hε hε₁
  subst H
  let H := effective A χ
  let r := κ * ε
  have hr : 0 < r := mul_pos hk hε
  have hD := (DomainClassBasic.proof Ω D n hd hclass).1
  obtain ⟨ζ, hζ, hζb, hζ0, hζ1⟩ := hcut D n hclass r hr
    ((mul_le_of_le_one_right hk.le hε₁).trans (min_le_left ..))
  have h01 (x : Point d) (hx : x ∈ closure D) :
      0 ≤ ζ x ∧ ζ x ≤ 1 ∧ ε * ‖fderiv ℝ ζ x‖ ≤ L := by
    obtain ⟨h0, h1, hb⟩ := hζb x hx
    refine ⟨h0, h1, (mul_le_mul_of_nonneg_left hb hε.le).trans_eq ?_⟩
    dsimp [r, L]
    field_simp
  have houter : EqOn ζ 1 (D \ boundaryStrip D (2 * κ * ε)) := by
    simpa only [r, mul_assoc] using hζ1
  refine ⟨ζ, hζ, hζ0, houter, fun x hx => ⟨(h01 x hx).1, (h01 x hx).2.1,
    (h01 x hx).2.2.trans (by dsimp [C]; linarith)⟩, ?_⟩
  intro bc ℓ u v hu hv hU hV μ hh
  have hWL : MemLp (gradVec v) 2 (volume.restrict D) := by
    obtain ⟨h, _⟩ := hV.1
    exact h
  have truncate (k : ℕ) (hk' : k ≤ 2 * d + 6) : CoefficientBound k M A :=
    fun j hj => hAb j (hj.trans hk')
  have hc := hcolumns A χ hA hAs (truncate _ (by omega)) hχ
  have hb := hdefects A χ hA hAs (truncate _ (by omega)) hχ
  obtain ⟨Φ, hΦ, hΦb⟩ := hpot A χ hAs hχ
  have hχ0 (k β y) : ‖χ k β y‖ ≤ K := hc k β [] (by simp) y
  have hχ1 (j k β y) : ‖derivCoord j (χ k β) y‖ ≤ K := hc k β [j] (by simp) y
  have hb0 (i k β y) : ‖fluxDefect A H χ i k β y‖ ≤ B0 := hb i k β [] (by simp) y
  have hΦ0 (j i k β y) : ‖Φ j i k β y‖ ≤ P 0 * B0 :=
    hΦb 0 B0 (by simpa only [zero_add] using hb) j i k β [] (by simp) y
  have hScaled : ScaledCoeffBound 0 1 D M (oscillating A ε) := by
    intro i j α β k hk' x _
    simpa only [pow_zero, one_mul] using
      LipCoefficientRescale.proof 0 M A hM hAs (truncate 0 (by omega)) ε 1 hε zero_lt_one
        i j α β k hk' x (mem_univ _)
  have hEntry (x : Point d) (i j : Fin d) (α β : Fin m) : ‖A x i j α β‖ ≤ M := by
    simpa [oscillating] using LipCoefficientRescale.proof 0 M A hM hAs (truncate 0 (by omega)) 1 1
      zero_lt_one zero_lt_one i j α β 0 le_rfl x (mem_univ _)
  let W := gradVec v
  let B := lpNorm W 2 μ + lpNorm (hessian v) 2 μ
  let a : FluxField d m := D.indicator (fun x => ζ x • W x)
  let e := fun x => ε • fderiv ℝ a x
  let s := fun x => rows (slowRows χ ε x (e x))
  let t := fun x => rows (fastRows χ ε x (a x))
  let p := fun x => rows (potentialRows Φ ε x (e x))
  let T := oscillating A ε
  let U := fun x => tensorMap (H - T x) ((W - a) x)
  let V := fun x => tensorMap (T x) (s x)
  let R := U - V
  let z := correction χ ε a
  let G := gradVec u - W - gradVec z
  have hh' : MemLp (hessian v) 2 μ := by simpa [exponent] using hh
  obtain ⟨ha, ha0, hal, han, hrl, hrn, hel, hen⟩ := cutoff_fields hD hr hε hL hζ
    (fun x hx => h01 x (subset_closure hx)) (fun _ hx => hζ0 (Or.inr hx)) hζ1 hv hWL hh'
  have hw := grad_smooth_near hv
  have hDw := l2_dom (smooth_aemeasurable hD fun x hx =>
      (smoothAt_of_near hw (subset_closure hx)).fderiv_right (by simp))
    hh' (norm_nonneg (gradCoordinates d m))
    ((ae_restrict_mem hD.measurableSet).mono fun x hx =>
      grad_fderiv_bound (smoothAt_of_near hv (subset_closure hx)))
  obtain ⟨_, hstripn⟩ := hstrip D n hclass W hw hWL hDw.1 (3 * r) (by positivity)
  have hsqrt : ε ≤ Real.sqrt ε :=
    (Real.mul_self_sqrt hε.le).symm.le.trans (mul_le_of_le_one_left (Real.sqrt_nonneg ε)
      ((Real.sqrt_le_sqrt hε₁).trans_eq Real.sqrt_one))
  have hB : 0 ≤ B := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hsB : 0 ≤ Real.sqrt ε * B := mul_nonneg (Real.sqrt_nonneg _) hB
  let B' := Real.sqrt ε * B
  have hcollar : lpNorm W 2 (volume.restrict (boundaryStrip D (3 * r))) ≤ S0 * B' := by
    have hs3 : Real.sqrt (3 * r) = Real.sqrt (3 * κ) * Real.sqrt ε := by
      rw [show 3 * r = (3 * κ) * ε by dsimp [r]; ring, Real.sqrt_mul (by positivity)]
    have hn : lpNorm W 2 (volume.restrict (boundaryStrip D (3 * r))) ≤
        S * Real.sqrt (3 * r) * (lpNorm W 2 μ + lpNorm (fderiv ℝ W) 2 μ) := by
      simpa only [normLp, exponent, ENNReal.ofReal_ofNat] using hstripn
    have hB0' : lpNorm W 2 μ + lpNorm (fderiv ℝ W) 2 μ ≤ max 1 ‖gradCoordinates d m‖ * B := by
      dsimp [B]
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left lpNorm_nonneg (le_max_left _ _))
        (hDw.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg))
    exact (hn.trans (mul_le_mul_of_nonneg_left hB0' (by positivity))).trans_eq
      (by rw [hs3]; dsimp [S0, B']; ring)
  have heB : lpNorm e 2 μ ≤ E0 * B' := by
    have h1 : ε * ‖gradCoordinates d m‖ * lpNorm (hessian v) 2 μ ≤
        ‖gradCoordinates d m‖ * B' := by
      dsimp [B', B]
      calc
        _ ≤ Real.sqrt ε * ‖gradCoordinates d m‖ * lpNorm (hessian v) 2 μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt
            (norm_nonneg (gradCoordinates d m))) lpNorm_nonneg
        _ = ‖gradCoordinates d m‖ * (Real.sqrt ε * lpNorm (hessian v) 2 μ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lpNorm_nonneg)
            (Real.sqrt_nonneg _)) (norm_nonneg (gradCoordinates d m))
    exact hen.trans (by dsimp [E0]; rw [add_mul, mul_assoc L]; gcongr)
  let shift : Point d → Point d := fun x => ε⁻¹ • x
  have hsmooth : ContDiff ℝ ∞ shift := contDiff_id.const_smul _
  have hχs (k β) : ContDiff ℝ ∞ (fun x => χ k β (shift x)) := (hχ k β).1.comp hsmooth
  have heS : ContDiff ℝ ∞ e := (ha.fderiv_right (m := ∞) (by simp)).const_smul ε
  have haC (q : Fin d × Fin m) : ContDiff ℝ ∞ (fun x => a x q) :=
    (contDiff_piLp_apply (i := q) 2).comp ha
  have heC (j : Fin d) (q : Fin d × Fin m) : ContDiff ℝ ∞ (fun x => e x (basis j) q) :=
    (contDiff_piLp_apply (i := q) 2).comp (heS.clm_apply contDiff_const)
  have hz : ContDiff ℝ ∞ z := by
    have h : ContDiff ℝ ∞ (fun x => ∑ q, a x q • χ q.1 q.2 (shift x)) :=
      ContDiff.sum fun q _ => (haC q).smul (hχs q.1 q.2)
    exact h.const_smul ε
  have hss : ContDiff ℝ ∞ s := rows_contDiff fun i =>
    ContDiff.sum fun q _ => (heC i q).smul (hχs q.1 q.2)
  have hts : ContDiff ℝ ∞ t := rows_contDiff fun i => ContDiff.sum fun q _ =>
    (haC q).smul ((smooth_derivCoord (hχ q.1 q.2).1 i).comp hsmooth)
  have hps : ContDiff ℝ ∞ p := rows_contDiff fun i => ContDiff.sum fun q _ =>
    ContDiff.sum fun j _ => (heC j q).smul ((hΦ.1 j i q.1 q.2).1.comp hsmooth)
  have hzL := l2_dom hz.continuous.aestronglyMeasurable hal
    (show 0 ≤ ε * count d m * K by positivity)
    (Eventually.of_forall (correction_norm hε.le hχ0 a))
  have hsL := l2_dom hss.continuous.aestronglyMeasurable hel hK0
    (Eventually.of_forall fun x => slow_norm hχ0 ε x (e x))
  have htL := l2_dom hts.continuous.aestronglyMeasurable hal hK0
    (Eventually.of_forall fun x => fast_norm hχ1 ε x (a x))
  have hpL := l2_dom hps.continuous.aestronglyMeasurable hel hP0
    (Eventually.of_forall fun x => potential_norm hΦ0 ε x (e x))
  have hzG : gradVec z = s + t := funext (correction_grad hε ha fun k β => (hχ k β).1)
  have hzNear : SmoothNear (closure D) z := ⟨univ, isOpen_univ, subset_univ _, hz.contDiffOn⟩
  have hzE := density Ω D n hd hclass bc z hzNear (Or.inr ⟨hzL.1, hzG ▸ hsL.1.add htL.1⟩)
    (fun _ x hx => by
      have hxD := Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hx
      simp [z, correction, a, indicator_of_notMem hxD])
  have lin := EnergyGradientLinear.proof (m := m) D bc
  have hneg (Y : FluxField d m) (hY : EnergyGradient bc D Y) : EnergyGradient bc D (-Y) := by
    simpa using lin.2.2.1 (-1) Y hY
  have hG : EnergyGradient bc D G := by
    simp only [G, sub_eq_add_neg]
    exact lin.2.1 _ _ (lin.2.1 _ _ hU.1 (hneg _ hV.1)) (hneg _ hzE)
  have hGL : MemLp G 2 μ := by obtain ⟨h, _⟩ := hG; exact h
  have hTs (i j α β) : ContDiff ℝ ∞ (fun x => T x i j α β) := (hAs.2 i j α β).comp hsmooth
  have hTb : SmoothCoeffNear (closure D) T :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hTs i j α β).contDiffOn⟩
  have hTL : Elliptic ell T := ⟨hA.1, fun x => hA.2 (shift x)⟩
  have hUv := l2_dom (smooth_aemeasurable hD fun x hx =>
    tensor_smooth (fun i j α β => contDiffAt_const.sub (hTs i j α β).contDiffAt)
      ((smoothAt_of_near hw (subset_closure hx)).sub ha.contDiffAt))
    hrl hD0 (Eventually.of_forall fun x => tensor_bound
      (add_nonneg (by positivity) hB0.le) (tensor_diff_bound hχ hM hEntry hχ1 hb0 (shift x)) ((W - a) x))
  have hVv := l2_dom (smooth_aemeasurable hD fun x _ =>
    tensor_smooth (fun i j α β => (hTs i j α β).contDiffAt) hss.contDiffAt)
    hsL.1 hA0 (Eventually.of_forall fun x => tensor_bound hM (hEntry (shift x)) (s x))
  have hR : MemLp R 2 μ := hUv.1.sub hVv.1
  have hRn : lpNorm R 2 μ ≤ R0 * B' := by
    refine (lpNorm_sub_le hUv.1 (by norm_num)).trans ?_
    calc
      _ ≤ D0 * (S0 * B') + A0 * (K0 * (E0 * B')) :=
        add_le_add (hUv.2.trans (mul_le_mul_of_nonneg_left (hrn.trans hcollar) hD0))
          (hVv.2.trans (mul_le_mul_of_nonneg_left
            (hsL.2.trans (mul_le_mul_of_nonneg_left heB hK0)) hA0))
      _ = _ := by dsimp [R0]; ring
  have hFlux (x : Point d) : actOnGradient T G x =
      actOnGradient T (gradVec u) x - actOnGradient (fun _ => H) W x + R x -
        rows (defectRows A H χ ε x (a x)) := by
    simp only [← tensorMap_apply, G, Pi.sub_apply, hzG, Pi.add_apply]
    exact residual_flux hχ ε x (gradVec u x) (W x) (a x) (s x)
  have hF : lpNorm (R + p) 2 μ ≤ (R0 + P0 * E0) * B' := by
    refine (lpNorm_add_le hR (by norm_num)).trans ?_
    exact (add_le_add hRn (hpL.2.trans (mul_le_mul_of_nonneg_left heB hP0))).trans_eq (by ring)
  have hGn : lpNorm G 2 μ ≤ G0 * B' := by
    have hK' : 0 ≤ (R0 + P0 * E0) * B' :=
      mul_nonneg (add_nonneg hR0 (mul_nonneg hP0 hE0)) hsB
    exact (residual_energy hD hTL hTb hScaled hK' hG (hR.add hpL.1) hF
      (add_pair_residual hΦ hε hU hV ha ha0 hR hFlux)).trans_eq (by dsimp [G0]; ring)
  let z' := lipCellTerm χ ε ζ W
  have hzz : EqOn z' z D := by
    intro x hx
    simp only [z', z, lipCellTerm, correction, a, indicator_of_mem hx, Fintype.sum_prod_type,
      PiLp.smul_apply, smul_smul, Finset.smul_sum]
    rfl
  have hG' : gradVec (u - v - z') =ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem hD.measurableSet, grad_sub_on hD hu hv] with x hx he
    have hzEq : (u - v - z') =ᶠ[𝓝 x] (u - v - z) :=
      mem_of_superset (hD.mem_nhds hx) fun y hy => by
        change u y - v y - z' y = u y - v y - z y
        rw [hzz hy]
    change gradCoordinates d m (fderiv ℝ (u - v - z') x) = _
    rw [hzEq.fderiv_eq]
    have huv : ContDiffAt ℝ ∞ (u - v) x :=
      (smoothAt_of_near hu (subset_closure hx)).sub (smoothAt_of_near hv (subset_closure hx))
    rw [fderiv_sub (huv.differentiableAt (by simp)) ((hz.differentiable (by simp)) x), map_sub]
    exact congrArg (· - gradVec z x) he
  have hZ : z' =ᵐ[μ] z := (ae_restrict_mem hD.measurableSet).mono fun _ hx => hzz hx
  have hBZ : lpNorm z' 2 μ ≤ C * ε * B := by
    rw [show lpNorm z' 2 μ = lpNorm z 2 μ from congrArg ENNReal.toReal (eLpNorm_congr_ae hZ)]
    calc
      _ ≤ (ε * count d m * K) * lpNorm W 2 μ :=
        hzL.2.trans (mul_le_mul_of_nonneg_left han (by positivity))
      _ ≤ _ := by
        rw [show ε * count d m * K = (count d m * K) * ε by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε.le)
          (le_add_of_nonneg_right lpNorm_nonneg) lpNorm_nonneg (mul_nonneg hC.le hε.le)
  have hBG : lpNorm (gradVec (u - v - z')) 2 μ ≤ C * Real.sqrt ε * B := by
    rw [show lpNorm (gradVec (u - v - z')) 2 μ = lpNorm G 2 μ from
      congrArg ENNReal.toReal (eLpNorm_congr_ae hG'), mul_assoc]
    exact hGn.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hsB)
  have hTG := l2_dom (smooth_aemeasurable hD fun x hx =>
    tensor_smooth (fun i j α β => (hTs i j α β).contDiffAt)
      (((smoothAt_of_near (grad_smooth_near hu) (subset_closure hx)).sub
        (smoothAt_of_near hw (subset_closure hx))).sub
          (smoothAt_of_near (grad_smooth_near hzNear) (subset_closure hx))))
    hGL hA0 (Eventually.of_forall fun x => tensor_bound hM (hEntry (shift x)) (G x))
  have hrem (x : Point d) (hx : x ∈ D) :
      lipCellFlux A H χ ε ζ W x = rows (defectRows A H χ ε x (a x)) := by
    apply WithLp.ofLp_injective 2
    funext q
    change ζ x * (∑ k, ∑ β, W x (k, β) * fluxDefect A H χ q.1 k β (shift x) q.2) =
      (∑ k : Fin d × Fin m, a x k • fluxDefect A H χ q.1 k.1 k.2 (shift x)).ofLp q.2
    simp [a, indicator_of_mem hx, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  have hrem' : (fun x => actOnGradient T (gradVec u) x -
      actOnGradient (fun _ => H) W x - lipCellFlux A H χ ε ζ W x) =ᵐ[μ]
      (fun x => tensorMap (T x) (G x)) - R := by
    refine (ae_restrict_mem hD.measurableSet).mono fun x hx => ?_
    change actOnGradient T (gradVec u) x - actOnGradient (fun _ => H) W x -
      lipCellFlux A H χ ε ζ W x = tensorMap (T x) (G x) - R x
    rw [hrem x hx]
    rw [tensorMap_apply, hFlux]
    abel
  have hnW := (lpNorm_sub_le hTG.1 (by norm_num)).trans
    ((add_le_add (hTG.2.trans (mul_le_mul_of_nonneg_left hGn hA0)) hRn).trans_eq
      (show A0 * (G0 * B') + R0 * B' = (A0 * G0 + R0) * B' by ring))
  have hnW' := hnW.trans (mul_le_mul_of_nonneg_right (show A0 * G0 + R0 ≤ C by dsimp [C]; linarith) hsB)
  simp only [LpBound, normLp, exponent, ENNReal.ofReal_ofNat]
  refine ⟨⟨hzL.1.ae_eq hZ.symm, hBZ⟩, ⟨hGL.ae_eq hG'.symm, hBG⟩,
    ⟨(hTG.1.sub hR).ae_eq hrem'.symm, ?_⟩⟩
  have hnorm := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) hrem')
  change lpNorm _ 2 μ = lpNorm _ 2 μ at hnorm
  rw [hnorm, mul_assoc]
  exact hnW'

end BoundaryLayers
