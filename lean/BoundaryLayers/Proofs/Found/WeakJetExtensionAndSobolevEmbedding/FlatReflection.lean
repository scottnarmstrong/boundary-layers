/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Finite reflection for the local estimates in PROOF §1.3, preceding the
compact-support Sobolev step used at SZ17 L1359–1365. -/

noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ContDiff ENNReal Topology Matrix

namespace BoundaryLayers

variable {q m : ℕ}

private def reflectionNode {k : ℕ} (i : Fin k) : ℝ := -((i : ℕ) + 1 : ℝ)
private theorem reflection_moments (k : ℕ) :
    ∃ c : Fin k → ℝ, ∀ b < k, ∑ i, c i * reflectionNode i ^ b = 1 := by
  let A := (Matrix.vandermonde (@reflectionNode k)).transpose
  have hn : Function.Injective (@reflectionNode k) := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (show ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) by
      unfold reflectionNode at hij
      linarith)
  have hA : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hn
  let c := A⁻¹.mulVec (fun _ => 1)
  refine ⟨c, fun b hb => ?_⟩
  have h : A.mulVec c = fun _ => 1 := by
    rw [show c = A⁻¹.mulVec (fun _ => 1) by rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  simpa [A, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using
    congrFun h ⟨b, hb⟩

private def lastFactor (q : ℕ) (a : ℝ) (i : Fin (q + 1)) : ℝ :=
  if i = Fin.last q then a else 1

private def scaleLast (q : ℕ) (a : ℝ) (ha : a ≠ 0) : Point (q + 1) ≃L[ℝ] Point (q + 1) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (q + 1) => ℝ)
  let f : (Fin (q + 1) → ℝ) ≃ₗ[ℝ] (Fin (q + 1) → ℝ) :=
    LinearEquiv.piCongrRight fun i =>
      (Units.mk0 (lastFactor q a i) (by unfold lastFactor; split <;> simp_all)) •
        LinearEquiv.refl ℝ ℝ
  e.trans (f.toContinuousLinearEquiv.trans e.symm)

private theorem scaleLast_apply {a : ℝ} (ha : a ≠ 0) (x : Point (q + 1)) (i : Fin (q + 1)) :
    scaleLast q a ha x i = lastFactor q a i * x i := by
  rfl

private theorem scaleLast_basis {a : ℝ} (ha : a ≠ 0) (i : Fin (q + 1)) :
    scaleLast q a ha (basis i) = lastFactor q a i • basis i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [scaleLast_apply, basis]
  · simp [scaleLast_apply, basis, h]

private theorem scaleLast_measure {a : ℝ} (ha : a ≠ 0) :
    Measure.map (scaleLast q a ha) volume = ENNReal.ofReal |a⁻¹| • volume := by
  let D : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := Matrix.diagonal (lastFactor q a)
  have hd : D.det = a := by
    rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp [lastFactor]
  let e := MeasurableEquiv.toLp 2 (Fin (q + 1) → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  have hconj : (scaleLast q a ha : Point (q + 1) → Point (q + 1)) =
      e ∘ D.toLin' ∘ e.symm := by
    funext x
    ext i
    simp only [scaleLast_apply, Function.comp_apply]
    change _ = (D.mulVec x.ofLp) i
    simp [D, Matrix.mulVec_diagonal]
  have hm : Measurable (D.toLin' : (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ)) :=
    (LinearMap.continuous_on_pi _).measurable
  rw [hconj, ← Measure.map_map e.measurable (hm.comp e.symm.measurable),
    ← Measure.map_map hm e.symm.measurable,
    hmp.symm.map_eq, Real.map_matrix_volume_pi_eq_smul_volume_pi (show D.det ≠ 0 by rwa [hd]),
    hd, Measure.map_smul, hmp.map_eq]
  exact e.measurable.aemeasurable

private theorem scaleLast_norm {a : ℝ} (ha : a ≠ 0) (h : 1 ≤ |a|) (x : Point (q + 1)) :
    ‖x‖ ≤ ‖scaleLast q a ha x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simp only [scaleLast_apply, Real.norm_eq_abs, abs_mul, mul_pow]
  have hi : 1 ≤ |lastFactor q a i| := by
    unfold lastFactor
    split <;> simp_all
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hi)

private def posHalf (q : ℕ) : Set (Point (q + 1)) := {x | 0 < x (Fin.last q)}
private def negHalf (q : ℕ) : Set (Point (q + 1)) := {x | x (Fin.last q) < 0}

private theorem posHalf_open : IsOpen (posHalf q) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last q)).continuous
private theorem negHalf_open : IsOpen (negHalf q) :=
  isOpen_lt (EuclideanSpace.proj (Fin.last q)).continuous continuous_const

private theorem scaleLast_restrict {a : ℝ} (ha : a < 0) :
    Measure.map (scaleLast q a ha.ne) (volume.restrict (negHalf q)) =
      ENNReal.ofReal |a⁻¹| • volume.restrict (posHalf q) := by
  have hpre : (scaleLast q a ha.ne) ⁻¹' posHalf q = negHalf q := by
    ext x
    simp only [mem_preimage, posHalf, negHalf, mem_ofPred_eq, scaleLast_apply, lastFactor]
    exact ⟨fun h => neg_of_mul_pos_right h ha.le, mul_pos_of_neg_of_neg ha⟩
  rw [← hpre, ← Measure.restrict_map (scaleLast q a ha.ne).continuous.measurable
    posHalf_open.measurableSet, scaleLast_measure, Measure.restrict_smul]

private def stepBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def halfStep (t : ℝ) : ℝ := if 0 < t then 1 - stepBump t else 0

private theorem halfStep_zero {t : ℝ} (ht : t ≤ 1) : halfStep t = 0 := by
  by_cases hp : 0 < t
  · have hb : stepBump t = 1 := stepBump.one_of_mem_closedBall (by
      simpa [stepBump, Metric.mem_closedBall, Real.dist_eq, abs_of_pos hp] using ht)
    simp [halfStep, hp, hb]
  · simp [halfStep, hp]
private theorem halfStep_smooth : ContDiff ℝ ∞ halfStep := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : 0 < t
  · exact (((contDiff_const (c := (1 : ℝ))).sub stepBump.contDiff).contDiffAt (x := t)).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun s hs => by simp [halfStep, hs])
  · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      ((gt_mem_nhds (show t < 1 by linarith)).mono fun _ hs => halfStep_zero hs.le)
private theorem halfStep_one {t : ℝ} (ht : 2 ≤ t) : halfStep t = 1 := by
  have hp : 0 < t := by linarith
  have hb : stepBump t = 0 := stepBump.zero_of_le_dist
    (by simpa [stepBump, Real.dist_eq, abs_of_pos hp] using ht)
  simp [halfStep, hp, hb]
private theorem halfStep_deriv_zero {t : ℝ} (ht : 2 < t) : deriv halfStep t = 0 := by
  have he : halfStep =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds ht).mono fun _ hx => halfStep_one hx.le
  rw [he.deriv_eq, deriv_const]

private theorem halfStep_bounds :
    ∃ B ≥ (0 : ℝ), (∀ t, ‖halfStep t‖ ≤ 1) ∧ (∀ t, ‖deriv halfStep t‖ ≤ B) := by
  have hk : HasCompactSupport (deriv halfStep) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2))
    intro t ht
    by_cases h : t < 1
    · have he : halfStep =ᶠ[𝓝 t] fun _ => 0 :=
        (gt_mem_nhds h).mono fun _ hx => halfStep_zero hx.le
      rw [he.deriv_eq, deriv_const]
    · exact halfStep_deriv_zero (lt_of_not_ge fun ht' => ht ⟨by linarith, ht'⟩)
  have hd := halfStep_smooth.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuous hd
  refine ⟨max B 0, le_max_right _ _, ?_, fun t => (hB t).trans (le_max_left _ _)⟩
  intro t
  by_cases ht : 0 < t
  · simp only [halfStep, ht, ite_true, Real.norm_of_nonneg (sub_nonneg.mpr stepBump.le_one)]
    linarith [stepBump.nonneg' t]
  · simp [halfStep, ht]

private def CoordWeak {d : ℕ} (D : Set (Point d)) (i : Fin d) (u g : Field d m) : Prop :=
  ∀ φ, EnergyTest .dirichlet D φ →
    (∫ x in D, inner ℝ (u x) (derivCoord i φ x)) = -(∫ x in D, inner ℝ (g x) (φ x))

private def stripCut (q n : ℕ) (x : Point (q + 1)) : ℝ :=
  halfStep (((n : ℝ) + 1) * x (Fin.last q))

private theorem stripCut_smooth (n : ℕ) : ContDiff ℝ ∞ (stripCut q n) :=
  halfStep_smooth.comp (((n : ℝ) + 1) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).contDiff

private theorem derivCoord_smul {d : ℕ} {a : Point d → ℝ} {φ : Field d m}
    (ha : Differentiable ℝ a) (hφ : Differentiable ℝ φ) (i : Fin d) (x : Point d) :
    derivCoord i (fun y => a y • φ y) x =
      a x • derivCoord i φ x + derivCoord i a x • φ x := by
  change fderiv ℝ (a • φ) x (basis i) = _
  rw [fderiv_smul (ha x) (hφ x)]
  rfl

private theorem stripCut_deriv (n : ℕ) (x : Point (q + 1)) (i : Fin (q + 1)) :
    derivCoord i (stripCut q n) x =
      if i = Fin.last q then
        deriv halfStep (((n : ℝ) + 1) * x (Fin.last q)) * ((n : ℝ) + 1)
      else 0 := by
  let L : Point (q + 1) →L[ℝ] ℝ := ((n : ℝ) + 1) • EuclideanSpace.proj (Fin.last q)
  have h : HasFDerivAt (halfStep ∘ L) (deriv halfStep (L x) • L) x :=
    ((halfStep_smooth.differentiable (by simp) (L x)).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt)
  change fderiv ℝ (halfStep ∘ L) x (basis i) = _
  rw [h.fderiv]
  by_cases h : i = Fin.last q
  · subst i
    simp [L, basis, mul_comm]
  · simp [L, basis, h, Ne.symm h]

private theorem stripCut_test {φ : Field (q + 1) m} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (n : ℕ) :
    EnergyTest .dirichlet (posHalf q) (fun x => stripCut q n x • φ x) := by
  change EnergyTest .dirichlet (posHalf q) (stripCut q n • φ)
  refine ⟨(stripCut_smooth n).smul hs, hc.smul_left, fun _ => ?_⟩
  have hsub : Function.support (fun x => stripCut q n x • φ x) ⊆
      {x : Point (q + 1) | 1 ≤ ((n : ℝ) + 1) * x (Fin.last q)} := by
    intro x hx
    by_contra hn
    apply hx
    change stripCut q n x • φ x = 0
    change ¬ 1 ≤ ((n : ℝ) + 1) * x (Fin.last q) at hn
    rw [stripCut, halfStep_zero (le_of_not_ge hn), zero_smul]
  have hh : IsClosed {x : Point (q + 1) | 1 ≤ ((n : ℝ) + 1) * x (Fin.last q)} :=
    isClosed_le continuous_const (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last q)).continuous)
  exact (closure_minimal hsub hh).trans fun x hx => by
    change 1 ≤ ((n : ℝ) + 1) * x (Fin.last q) at hx
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hx) (by positivity)

private theorem face_growth {φ : Field (q + 1) m} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hz : ∀ x, x (Fin.last q) = 0 → φ x = 0) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ x ∈ posHalf q, ‖φ x‖ ≤ C * x (Fin.last q) := by
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  let M := max C 0
  refine ⟨M, le_max_right _ _, fun x hx => ?_⟩
  let y := x - x (Fin.last q) • basis (Fin.last q)
  have hy : y (Fin.last q) = 0 := by simp [y, basis]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable (by simp) z) (fun z _ => (hC z).trans (le_max_left C 0))
    (convex_univ : Convex ℝ (univ : Set (Point (q + 1)))) (mem_univ y) (mem_univ x)
  rw [hz y hy, sub_zero, show x - y = x (Fin.last q) • basis (Fin.last q) by
    dsimp [y]; abel, norm_smul, show ‖basis (Fin.last q)‖ = 1 by simp [basis],
    mul_one, Real.norm_of_nonneg (le_of_lt hx)] at h
  exact h

/-- On the positive side a compact test may touch the plane if its normal
derivative is being tested and the test vanishes on the plane. -/
private theorem test_to_plane {u g φ : Field (q + 1) m} {i : Fin (q + 1)}
    (hu : Integrable u (volume.restrict (posHalf q)))
    (hg : Integrable g (volume.restrict (posHalf q)))
    (hw : CoordWeak (posHalf q) i u g) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hface : i = Fin.last q → ∀ x, x (Fin.last q) = 0 → φ x = 0) :
    (∫ x in posHalf q, inner ℝ (u x) (derivCoord i φ x)) =
      -(∫ x in posHalf q, inner ℝ (g x) (φ x)) := by
  obtain ⟨B, hB, hstep, hstep'⟩ := halfStep_bounds
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨D, hD⟩ := (hc.fderiv_apply ℝ (basis i)).exists_bound_of_continuous
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  let F := fun n x => stripCut q n x • φ x
  have hFs (n : ℕ) : ContDiff ℝ ∞ (F n) := (stripCut_smooth n).smul hs
  have hprod (n : ℕ) (x : Point (q + 1)) := derivCoord_smul
    ((stripCut_smooth (q := q) n).differentiable (by simp)) (hs.differentiable (by simp)) i x
  have hderivBound : ∃ C ≥ (0 : ℝ), ∀ n x, x ∈ posHalf q → ‖derivCoord i (F n) x‖ ≤ C := by
    by_cases hi : i = Fin.last q
    · obtain ⟨L, hL, hφ⟩ := face_growth hs hc (hface hi)
      refine ⟨max D 0 + 2 * B * L, by positivity, fun n x hx => ?_⟩
      rw [show derivCoord i (F n) x = _ from hprod n x, stripCut_deriv]
      simp only [show (i = Fin.last q) = True from eq_true hi, ite_true]
      apply (norm_add_le _ _).trans
      have hfirst : ‖stripCut q n x • derivCoord i φ x‖ ≤ max D 0 := by
        rw [norm_smul]
        simpa only [stripCut, derivCoord, one_mul] using mul_le_mul (hstep _) ((hD x).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
      apply add_le_add hfirst
      by_cases hh : 2 < ((n : ℝ) + 1) * x (Fin.last q)
      · rw [halfStep_deriv_zero hh, zero_mul, zero_smul, norm_zero]
        positivity
      · rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
        calc
          _ ≤ B * ((n : ℝ) + 1) * (L * x (Fin.last q)) := by
            gcongr
            · exact hstep' _
            · exact hφ x hx
          _ = (B * L) * (((n : ℝ) + 1) * x (Fin.last q)) := by ring
          _ ≤ 2 * B * L := by nlinarith only
              [mul_le_mul_of_nonneg_left (le_of_not_gt hh) (mul_nonneg hB hL)]
    · refine ⟨max D 0, le_max_right _ _, fun n x _ => ?_⟩
      rw [show derivCoord i (F n) x = _ from hprod n x, stripCut_deriv, ite_eq_right (fun h => hi h),
        zero_smul, add_zero, norm_smul]
      simpa only [stripCut, derivCoord, one_mul] using mul_le_mul (hstep _) ((hD x).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
  obtain ⟨C, hC, hbound⟩ := hderivBound
  have hevent {x : Point (q + 1)} (hx : x ∈ posHalf q) :
      ∀ᶠ n : ℕ in atTop, 2 < ((n : ℝ) + 1) * x (Fin.last q) :=
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const' hx).eventually_gt_atTop 2
  have heq {x : Point (q + 1)} (hx : x ∈ posHalf q) :
      ∀ᶠ n in atTop, F n x = φ x ∧ derivCoord i (F n) x = derivCoord i φ x := by
    filter_upwards [hevent hx] with n hn
    have hχ : stripCut q n x = 1 := halfStep_one hn.le
    constructor
    · simp [F, hχ]
    · rw [show derivCoord i (F n) x = _ from hprod n x, hχ, stripCut_deriv, halfStep_deriv_zero hn]
      simp
  have hleft : Tendsto (fun n => ∫ x in posHalf q, inner ℝ (u x) (derivCoord i (F n) x))
      atTop (𝓝 (∫ x in posHalf q, inner ℝ (u x) (derivCoord i φ x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * ‖u x‖)
    · exact fun n => hu.aestronglyMeasurable.inner
        (((hFs n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    · exact hu.norm.const_mul _
    · intro n
      filter_upwards [ae_restrict_mem posHalf_open.measurableSet] with x hx
      exact (norm_inner_le_norm _ _).trans (by rw [mul_comm C]; gcongr; exact hbound n x hx)
    · filter_upwards [ae_restrict_mem posHalf_open.measurableSet] with x hx
      exact tendsto_const_nhds.congr' ((heq hx).mono fun n hn => congrArg (inner ℝ (u x)) hn.2.symm)
  have hright : Tendsto (fun n => ∫ x in posHalf q, inner ℝ (g x) (F n x))
      atTop (𝓝 (∫ x in posHalf q, inner ℝ (g x) (φ x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => max A 0 * ‖g x‖)
    · exact fun n => hg.aestronglyMeasurable.inner (hFs n).continuous.aestronglyMeasurable
    · exact hg.norm.const_mul _
    · intro n
      exact Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans (by
        rw [mul_comm (max A 0)]
        gcongr
        rw [norm_smul]
        exact (mul_le_mul (hstep _) ((hA x).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    · filter_upwards [ae_restrict_mem posHalf_open.measurableSet] with x hx
      exact tendsto_const_nhds.congr' ((heq hx).mono fun n hn => congrArg (inner ℝ (g x)) hn.1.symm)
  exact tendsto_nhds_unique hleft (hright.neg.congr
    fun n => (hw (F n) (stripCut_test hs hc n)).symm)

private theorem integrable_pair {d : ℕ} {μ : Measure (Point d)} {u φ : Field d m}
    (hu : Integrable u μ) (hs : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => inner ℝ (u x) (φ x)) μ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs
  refine (hu.norm.mul_const (max C 0)).mono
    (hu.aestronglyMeasurable.inner hs.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _))]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _))
    (norm_nonneg _))
private def jac (a : ℝ) := |a⁻¹|
private def reflectTerm {a : ℝ} (ha : a < 0) (c : ℝ) (u : Field (q + 1) m) :
    Field (q + 1) m :=
  (negHalf q).indicator (c • (u ∘ scaleLast q a ha.ne))

private def reflectField {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, a i < 0) (c : Fin k → ℝ)
    (u : Field (q + 1) m) : Field (q + 1) m :=
  (posHalf q).indicator u + ∑ b, reflectTerm (ha b) (c b) u

private theorem reflect_memLp {k : ℕ} {a : Fin k → ℝ} (ha : ∀ b, a b < 0)
    (c : Fin k → ℝ) (u : Field (q + 1) m) (p : ℝ≥0∞)
    (hu : MemLp u p (volume.restrict (posHalf q))) :
    MemLp (reflectField ha c u) p volume := by
  apply ((memLp_indicator_iff_restrict posHalf_open.measurableSet).mpr hu).add
  refine memLp_finsetSum' _ (fun b _ => (memLp_indicator_iff_restrict
    negHalf_open.measurableSet).mpr ?_)
  refine (MemLp.const_smul ?_ (c b))
  apply MemLp.comp_of_map _ (scaleLast q (a b) (ha b).ne).continuous.measurable.aemeasurable
  rw [scaleLast_restrict (ha b)]
  exact hu.smul_measure ENNReal.ofReal_ne_top
private theorem reflectTerm_norm {a : ℝ} (ha : a < 0) (ha' : 1 ≤ |a|)
    (c : ℝ) {u : Field (q + 1) m} (hu : MemLp u 2 (volume.restrict (posHalf q))) :
    lpNorm (reflectTerm ha c u) 2 volume ≤ |c| * lpNorm u 2 (volume.restrict (posHalf q)) := by
  let ν := volume.restrict (negHalf q)
  let μ := volume.restrict (posHalf q)
  let e := scaleLast q a ha.ne
  have hm : Measure.map e ν = ENNReal.ofReal (jac a) • μ := scaleLast_restrict ha
  have hφ : MemLp u 2 (Measure.map e ν) := by
    rw [hm]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  have he : eLpNorm (u ∘ e) 2 ν = eLpNorm u 2 (Measure.map e ν) :=
    (eLpNorm_map_measure hφ.aestronglyMeasurable e.continuous.measurable.aemeasurable).symm
  have hj : ENNReal.ofReal (jac a) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, jac, abs_inv]
    exact (inv_le_one₀ (abs_pos.mpr ha.ne)).mpr ha'
  have hle : eLpNorm (u ∘ e) 2 ν ≤ eLpNorm u 2 μ := by
    rw [he, hm]
    apply eLpNorm_mono_measure
    exact Measure.le_iff.mpr fun S hS => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left (zero_le : 0 ≤ μ S) hj
  rw [reflectTerm]
  have hi : lpNorm ((negHalf q).indicator (c • (u ∘ e))) 2 volume =
      lpNorm (c • (u ∘ e)) 2 ν := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict negHalf_open.measurableSet]
  change lpNorm ((negHalf q).indicator (c • (u ∘ e))) 2 volume ≤ _
  rw [hi, lpNorm_const_smul, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hu.eLpNorm_ne_top hle) (abs_nonneg _)

private theorem reflect_pair {k : ℕ} {a : Fin k → ℝ} (ha : ∀ b, a b < 0)
    (c : Fin k → ℝ) {u φ : Field (q + 1) m}
    (hu : Integrable u (volume.restrict (posHalf q))) (hs : Continuous φ)
    (hc : HasCompactSupport φ) :
    (∫ x, inner ℝ (reflectField ha c u x) (φ x)) =
      ∫ x in posHalf q, inner ℝ (u x)
        (φ x + ∑ b, (jac (a b) * c b) • φ ((scaleLast q (a b) (ha b).ne).symm x)) := by
  let T := fun b => scaleLast q (a b) (ha b).ne
  have hpos := integrable_pair hu hs hc
  have hPB (b : Fin k) : Integrable (fun y => inner ℝ (u y) (φ ((T b).symm y)))
      (volume.restrict (posHalf q)) := by
    let e : Point (q + 1) ≃L[ℝ] Point (q + 1) := (T b).symm
    let ψ : Field (q + 1) m := φ ∘ e
    have hψ : Continuous ψ := hs.comp e.continuous
    have hcψ : HasCompactSupport ψ := hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
    exact integrable_pair hu hψ hcψ
  have hneg (b : Fin k) : Integrable (fun x => inner ℝ (u (T b x)) (φ x))
      (volume.restrict (negHalf q)) := by
    have hm : Integrable (fun y => inner ℝ (u y) (φ ((T b).symm y)))
        (Measure.map (T b) (volume.restrict (negHalf q))) := by
      rw [show Measure.map (T b) (volume.restrict (negHalf q)) = _ from scaleLast_restrict (ha b)]
      exact (hPB b).smul_measure ENNReal.ofReal_ne_top
    have hi := hm.comp_measurable (T b).continuous.measurable
    rw [show ((fun y => inner ℝ (u y) (φ ((T b).symm y))) ∘ T b) =
        (fun x => inner ℝ (u (T b x)) (φ x)) by
      funext x
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]] at hi
    exact hi
  have hnegI (b : Fin k) : Integrable (fun x => inner ℝ (reflectTerm (ha b) (c b) u x) (φ x)) := by
    have h : Integrable ((negHalf q).indicator (fun x => c b * inner ℝ (u (T b x)) (φ x)))
        (volume : Measure (Point (q + 1))) :=
      (integrable_indicator_iff negHalf_open.measurableSet).mpr ((hneg b).const_mul (c b))
    refine h.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ negHalf q <;>
      simp [reflectTerm, hx, T, real_inner_smul_left]
  have hposI : Integrable (fun x => inner ℝ ((posHalf q).indicator u x) (φ x)) := by
    have hh : Integrable ((posHalf q).indicator (fun x => inner ℝ (u x) (φ x)))
        (volume : Measure (Point (q + 1))) := (integrable_indicator_iff posHalf_open.measurableSet).mpr hpos
    refine hh.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ posHalf q <;> simp [hx]
  have hright (b : Fin k) : Integrable (fun x => inner ℝ (u x)
      ((jac (a b) * c b) • φ ((T b).symm x))) (volume.restrict (posHalf q)) := by
    simp only [real_inner_smul_right]
    exact (hPB b).const_mul _
  simp only [reflectField, Pi.add_apply, Finset.sum_apply, inner_add_left, sum_inner,
    inner_add_right, inner_sum]
  rw [integral_add hposI (integrable_finsetSum _ fun b _ => hnegI b),
    integral_add hpos (integrable_finsetSum _ fun b _ => hright b),
    integral_finsetSum _ (fun b _ => hnegI b), integral_finsetSum _ (fun b _ => hright b)]
  congr 1
  · rw [← integral_indicator posHalf_open.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ posHalf q <;> simp [hx]
  · apply Finset.sum_congr rfl
    intro b _
    have hh : (fun x => inner ℝ (reflectTerm (ha b) (c b) u x) (φ x)) =
        (negHalf q).indicator (fun x => c b * inner ℝ (u (T b x)) (φ x)) := by
      funext x
      by_cases hx : x ∈ negHalf q <;> simp [reflectTerm, hx, T, real_inner_smul_left]
    rw [hh, integral_indicator negHalf_open.measurableSet, integral_const_mul]
    let f := fun y => inner ℝ (u y) (φ ((T b).symm y))
    have he := integral_map_equiv (μ := volume.restrict (negHalf q))
      (T b).toHomeomorph.toMeasurableEquiv f
    change (∫ y, f y ∂Measure.map (T b) (volume.restrict (negHalf q))) =
      ∫ x in negHalf q, f (T b x) at he
    rw [show Measure.map (T b) (volume.restrict (negHalf q)) = _ from scaleLast_restrict (ha b),
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at he
    simp only [f, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul] at he
    rw [← he]
    simp only [real_inner_smul_right, integral_const_mul, jac]
    ring

private theorem scaleLast_symm_basis {a : ℝ} (ha : a ≠ 0) (i : Fin (q + 1)) :
    (scaleLast q a ha).symm (basis i) = (lastFactor q a i)⁻¹ • basis i := by
  apply (scaleLast q a ha).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, scaleLast_basis, smul_smul,
    inv_mul_cancel₀ (by unfold lastFactor; split <;> simp_all), one_smul]

private theorem scaleLast_symm_face {a : ℝ} (ha : a ≠ 0) {x : Point (q + 1)}
    (hx : x (Fin.last q) = 0) : (scaleLast q a ha).symm x = x := by
  apply (scaleLast q a ha).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  rw [scaleLast_apply]
  by_cases h : i = Fin.last q
  · subst i
    simp [hx]
  · simp [lastFactor, h]

private theorem derivCoord_comp_reflect {a : ℝ} (ha : a ≠ 0)
    {φ : Field (q + 1) m} (hφ : Differentiable ℝ φ) (i : Fin (q + 1)) (x : Point (q + 1)) :
    derivCoord i (φ ∘ (scaleLast q a ha).symm) x =
      (lastFactor q a i)⁻¹ • derivCoord i φ ((scaleLast q a ha).symm x) := by
  rw [derivCoord, fderiv_comp x (hφ _)
    (scaleLast q a ha).symm.differentiable.differentiableAt]
  simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, scaleLast_symm_basis, map_smul, derivCoord]

private theorem reflect_weak {k : ℕ} {a : Fin k → ℝ} (ha : ∀ b, a b < 0)
    (c : Fin k → ℝ) {u g : Field (q + 1) m} (i : Fin (q + 1))
    (hu : Integrable u (volume.restrict (posHalf q)))
    (hg : Integrable g (volume.restrict (posHalf q)))
    (hw : CoordWeak (posHalf q) i u g) (hc : i = Fin.last q → ∑ b, c b = 1) :
    CoordWeak univ i (reflectField ha c u)
      (reflectField ha (fun b => c b * lastFactor q (a b) i) g) := by
  intro φ hφ
  have hdφ : Continuous (derivCoord i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := basis i))
  have hcφ : HasCompactSupport (derivCoord i φ) := hφ.2.1.fderiv_apply ℝ (basis i)
  rw [Measure.restrict_univ, reflect_pair ha c hu hdφ hcφ, reflect_pair ha _ hg hφ.1.continuous hφ.2.1]
  let e := fun b => (scaleLast q (a b) (ha b).ne).symm
  let r := fun b => jac (a b) * (c b * lastFactor q (a b) i)
  let φb := fun b => r b • (φ ∘ e b)
  let ψ : Field (q + 1) m := fun x => φ x + ∑ b, φb b x
  have hs (b : Fin k) : ContDiff ℝ ∞ (φb b) :=
    (hφ.1.comp (e b).contDiff).const_smul (r b)
  have hcs (b : Fin k) : HasCompactSupport (φb b) :=
    (hφ.2.1.comp_isClosedEmbedding (e b).toHomeomorph.isClosedEmbedding).smul_left
  have hp : ContDiff ℝ ∞ ψ := hφ.1.add (ContDiff.sum fun b _ => hs b)
  have hcc (s : Finset (Fin k)) : HasCompactSupport (∑ b ∈ s, φb b) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [HasCompactSupport]
    | insert b s hb ih => rw [Finset.sum_insert hb]; exact (hcs b).add ih
  have hpc : HasCompactSupport ψ := by
    have heq : ψ = φ + ∑ b, φb b := by
      funext x
      simp only [ψ, Pi.add_apply, Finset.sum_apply]
    rw [heq]
    exact hφ.2.1.add (hcc Finset.univ)
  have hf (hi : i = Fin.last q) (x : Point (q + 1)) (hx : x (Fin.last q) = 0) :
      ψ x = 0 := by
    have hr (b : Fin k) : r b = -c b := by
      have hne := (ha b).ne
      dsimp [r, jac]
      rw [hi, lastFactor, abs_of_neg (inv_neg''.mpr (ha b))]
      simp only [ite_true]
      field_simp
    have hφb (b : Fin k) : φb b x = (-c b) • φ x := by
      change r b • φ (e b x) = _
      rw [hr, show e b x = x from scaleLast_symm_face (ha b).ne hx]
    simp only [ψ, hφb, ← Finset.sum_smul, Finset.sum_neg_distrib, hc hi, neg_smul, one_smul,
      add_neg_cancel]
  have hd (x : Point (q + 1)) : derivCoord i ψ x =
      derivCoord i φ x + ∑ b, (jac (a b) * c b) • derivCoord i φ (e b x) := by
    have hdφ := hφ.1.differentiable (by simp)
    have hds (b : Fin k) := (hs b).differentiable (by simp)
    have hdall : Differentiable ℝ (fun y => ∑ b, φb b y) :=
      Differentiable.fun_sum fun b _ => hds b
    change fderiv ℝ (φ + (fun y => ∑ b, φb b y)) x (basis i) = _
    rw [fderiv_add (hdφ x) (hdall x), fderiv_fun_sum (fun b _ => hds b x)]
    simp only [add_apply, _root_.sum_apply, derivCoord]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    have hn : lastFactor q (a b) i ≠ 0 := by
      unfold lastFactor
      split
      · exact (ha b).ne
      · norm_num
    have hderiv : derivCoord i (φb b) x = r b • derivCoord i (φ ∘ e b) x := by
      change fderiv ℝ (r b • (φ ∘ e b)) x (basis i) = _
      rw [fderiv_const_smul ((hdφ.comp (e b).differentiable) x) (r b)]
      rfl
    change derivCoord i (φb b) x = (jac (a b) * c b) • derivCoord i φ (e b x)
    rw [hderiv, show derivCoord i (φ ∘ e b) x =
        (lastFactor q (a b) i)⁻¹ • derivCoord i φ (e b x) from
        derivCoord_comp_reflect (ha b).ne hdφ i x, smul_smul]
    congr 1
    dsimp [r]
    field_simp
  have h := test_to_plane hu hg hw hp hpc hf
  simp_rw [hd] at h
  exact h

private theorem coordWeak_hasWeakGradient {d : ℕ} {D : Set (Point d)} {u : Field d m}
    {g : Fin d → Field d m} (hu : MemLp u 2 (volume.restrict D))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict D))
    (hU : Integrable u (volume.restrict D)) (hG : ∀ i, Integrable (g i) (volume.restrict D))
    (hw : ∀ i, CoordWeak D i u (g i)) :
    HasWeakGradientOn D u (fun x => vec fun (i, α) => g i x α) := by
  have hm : MemLp (fun x => vec fun (i, α) => g i x α) 2 (volume.restrict D) := by
    rw [memLp_piLp_iff]
    rintro ⟨i, α⟩
    exact (memLp_piLp_iff.mp (hg i)) α
  refine ⟨hu, hm, fun i φ hφ => ?_⟩
  have hp : fluxRow (fun x => vec fun (i, α) => g i x α) i = g i := by
    funext x
    ext α
    rfl
  rw [hp]
  exact ⟨integrable_pair hU ((hφ.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := basis i))) (hφ.2.1.fderiv_apply ℝ (basis i)),
    integrable_pair (hG i) hφ.1.continuous hφ.2.1, hw i φ hφ⟩

private theorem coordWeak_add {d : ℕ} {D : Set (Point d)} {i : Fin d}
    {u v g h : Field d m}
    (hu : Integrable u (volume.restrict D)) (hv : Integrable v (volume.restrict D))
    (hg : Integrable g (volume.restrict D)) (hh : Integrable h (volume.restrict D))
    (hw : CoordWeak D i u g) (hw' : CoordWeak D i v h) :
    CoordWeak D i (u + v) (g + h) := by
  intro φ hφ
  have hs : Continuous (derivCoord i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := basis i))
  have hc : HasCompactSupport (derivCoord i φ) := hφ.2.1.fderiv_apply ℝ (basis i)
  simp only [Pi.add_apply, inner_add_left]
  rw [integral_add (integrable_pair hu hs hc) (integrable_pair hv hs hc),
    integral_add (integrable_pair hg hφ.1.continuous hφ.2.1)
      (integrable_pair hh hφ.1.continuous hφ.2.1), hw φ hφ, hw' φ hφ, neg_add]

private theorem compact_product_bounds {d : ℕ} {α : Point d → ℝ}
    (hs : ContDiff ℝ ∞ α) (hα : tsupport α ⊆ Metric.ball 0 1) :
    ∃ A ≥ (0 : ℝ), ∀ {m : ℕ} {D : Set (Point d)} {u : Field d m},
      MemLp u 2 (volume.restrict (D ∩ Metric.ball 0 1)) →
      MemLp (α • u) 2 (volume.restrict D) ∧ Integrable (α • u) (volume.restrict D) ∧
      lpNorm (α • u) 2 (volume.restrict D) ≤ A * lpNorm u 2 (volume.restrict (D ∩ Metric.ball 0 1)) := by
  have hC : HasCompactSupport α := (isCompact_closedBall (0 : Point d) 1).of_isClosed_subset
    isClosed_closure (hα.trans Metric.ball_subset_closedBall)
  obtain ⟨A, hA⟩ := hC.exists_bound_of_continuous hs.continuous
  refine ⟨max A 0, le_max_right _ _, fun {m D u} hu => ?_⟩
  let B : Set (Point d) := Metric.ball 0 1
  let μ : Measure (Point d) := volume.restrict D
  have hm : μ.restrict B = volume.restrict (D ∩ B) := by
    dsimp [μ]
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_comm]
  have hi : MemLp (B.indicator u) 2 μ := by
    rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet, hm]
    exact hu
  have hαz (x : Point d) (hx : x ∉ B) : α x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (hα h))
  have he : α • u = α • B.indicator u := by
    funext x
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, hαz x hx]
  have hdom (x : Point d) : ‖(α • u) x‖ ≤ max A 0 * ‖B.indicator u x‖ := by
    rw [he]
    change ‖α x • B.indicator u x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hA x).trans (le_max_left _ _)) (norm_nonneg _)
  have hh : MemLp (α • u) 2 μ := by
    refine (hi.norm.const_smul (max A 0)).mono' ?_ (Eventually.of_forall hdom)
    rw [he]
    exact hs.continuous.aestronglyMeasurable.smul hi.aestronglyMeasurable
  have hfin : μ B ≠ (⊤ : ℝ≥0∞) := (measure_mono (μ := μ) Metric.ball_subset_closedBall).trans_lt
    ((isCompact_closedBall (0 : Point d) 1).measure_lt_top)
      |>.ne
  refine ⟨hh, memLp_one_iff_integrable.mp (hh.mono_exponent_of_measure_support_ne_top
    (fun x hx => by simp [hαz x hx]) hfin (by norm_num)), ?_⟩
  refine (lpNorm_mono_real (hi.norm.const_smul (max A 0)) hdom).trans_eq ?_
  rw [lpNorm_const_smul]
  change ‖max A 0‖ * _ = _
  rw [Real.norm_of_nonneg (le_max_right _ _), lpNorm_norm hi.aestronglyMeasurable,
    ← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet, hm]

private theorem coordWeak_product {d : ℕ} {D : Set (Point d)} {i : Fin d}
    {u g : Field d m} {a : Point d → ℝ} (hu : MemLp u 2 (volume.restrict (D ∩ Metric.ball 0 1)))
    (hg : MemLp g 2 (volume.restrict (D ∩ Metric.ball 0 1)))
    (hw : CoordWeak (D ∩ Metric.ball 0 1) i u g) (hs : ContDiff ℝ ∞ a)
    (ha : tsupport a ⊆ Metric.ball 0 1) :
    CoordWeak D i (a • u) (derivCoord i a • u + a • g) := by
  intro φ hφ
  let K := D ∩ Metric.ball 0 1
  let b := derivCoord i a
  have hb : tsupport b ⊆ Metric.ball 0 1 := (tsupport_fderiv_apply_subset ℝ (basis i)).trans ha
  have hbs : ContDiff ℝ ∞ b := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have htest : EnergyTest .dirichlet K (a • φ) := by
    have hc : HasCompactSupport (a • φ) := HasCompactSupport.smul_left (f := a) hφ.2.1
    refine ⟨hs.smul hφ.1, hc, fun _ => ?_⟩
    intro x hx
    change x ∈ tsupport (fun y => a y • φ y) at hx
    have h₁ : x ∈ tsupport φ := tsupport_smul_subset_right a φ hx
    have h₂ : x ∈ tsupport a := tsupport_smul_subset_left a φ hx
    exact ⟨hφ.2.2 rfl h₁, ha h₂⟩
  have hzero {x : Point d} (hx : x ∉ Metric.ball 0 1) : a x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (ha h)
  have hzero' {x : Point d} (hx : x ∉ Metric.ball 0 1) : b x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hb h)
  have hμ : (volume.restrict D).restrict (Metric.ball 0 1) = volume.restrict K := by
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_comm]
  have hleft : (∫ x in K, inner ℝ ((a • u) x) (derivCoord i φ x)) =
      ∫ x in D, inner ℝ ((a • u) x) (derivCoord i φ x) := by
    rw [← hμ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hzero hx]
  have hright : (∫ x in K, inner ℝ ((b • u + a • g) x) (φ x)) =
      ∫ x in D, inner ℝ ((b • u + a • g) x) (φ x) := by
    rw [← hμ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hzero hx, hzero' hx]
  rw [← hleft, ← hright]
  obtain ⟨_, _, hU⟩ := compact_product_bounds hs ha
  obtain ⟨_, _, hB⟩ := compact_product_bounds hbs hb
  have hle : volume.restrict K ≤ volume.restrict D := Measure.restrict_mono inter_subset_left le_rfl
  have hIntA := (hU hu).2.1.mono_measure hle
  have hIntB := (hB hu).2.1.mono_measure hle
  have hIntG := (hU hg).2.1.mono_measure hle
  have hds : Continuous (derivCoord i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := basis i))
  have hdc : HasCompactSupport (derivCoord i φ) := hφ.2.1.fderiv_apply ℝ (basis i)
  have hpairA := integrable_pair hIntA hds hdc
  have hpairB := integrable_pair hIntB hφ.1.continuous hφ.2.1
  have hpairG := integrable_pair hIntG hφ.1.continuous hφ.2.1
  have h := hw (a • φ) htest
  have he (x : Point d) : inner ℝ (u x) (derivCoord i (a • φ) x) =
      inner ℝ ((a • u) x) (derivCoord i φ x) + inner ℝ ((b • u) x) (φ x) := by
    rw [show derivCoord i (a • φ) x = _ from derivCoord_smul
      (hs.differentiable (by simp)) (hφ.1.differentiable (by simp)) i x]
    simp [inner_add_right, real_inner_smul_left, real_inner_smul_right, b]
  simp_rw [he] at h
  rw [integral_add hpairA hpairB] at h
  simp only [Pi.add_apply, inner_add_left]
  rw [integral_add hpairB hpairG]
  have heq : (fun x => inner ℝ (g x) ((a • φ) x)) =
      (fun x => inner ℝ ((a • g) x) (φ x)) := by
    funext x
    change inner ℝ (g x) (a x • φ x) = inner ℝ (a x • g x) (φ x)
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [heq] at h
  linarith

private def cutWord {d : ℕ} (J : List (Fin d) → Field d m) :
    List (Fin d) → (Point d → ℝ) → List (Fin d) → Field d m
  | [], a, l => a • J l
  | i :: w, a, l => cutWord J w (derivCoord i a) l + cutWord J w a (i :: l)

private theorem cutWord_bounds {d : ℕ} (w : List (Fin d)) {a : Point d → ℝ}
    (hs : ContDiff ℝ ∞ a) (ha : tsupport a ⊆ Metric.ball 0 1) :
    ∃ C ≥ (0 : ℝ), ∀ {m k : ℕ} {D : Set (Point d)}
      (J : List (Fin d) → Field d m) (l : List (Fin d)) (N : ℝ),
      w.length + l.length ≤ k →
      (∀ v, v.length ≤ k → MemLp (J v) 2 (volume.restrict (D ∩ Metric.ball 0 1))) →
      (∀ v, v.length ≤ k → lpNorm (J v) 2 (volume.restrict (D ∩ Metric.ball 0 1)) ≤ N) →
      MemLp (cutWord J w a l) 2 (volume.restrict D) ∧
      Integrable (cutWord J w a l) (volume.restrict D) ∧
      lpNorm (cutWord J w a l) 2 (volume.restrict D) ≤ C * N := by
  induction w generalizing a with
  | nil =>
    obtain ⟨A, hA, hprod⟩ := compact_product_bounds hs ha
    refine ⟨A, hA, fun J l N hl hJ hN => ?_⟩
    have hh := hprod (hJ l (by simpa using hl))
    exact ⟨hh.1, hh.2.1, hh.2.2.trans (mul_le_mul_of_nonneg_left (hN l (by simpa using hl)) hA)⟩
  | cons i w ih =>
    obtain ⟨A, hA, h₁⟩ := ih (show ContDiff ℝ ∞ (derivCoord i a) from
      (hs.fderiv_right (by simp)).clm_apply (contDiff_const (c := basis i)))
      (show tsupport (derivCoord i a) ⊆ Metric.ball 0 1 from
        (tsupport_fderiv_apply_subset ℝ (basis i)).trans ha)
    obtain ⟨B, hB, h₂⟩ := ih hs ha
    refine ⟨A + B, add_nonneg hA hB, fun J l N hl hJ hN => ?_⟩
    have hp := h₁ J l N (by simp only [List.length_cons] at hl; omega) hJ hN
    have hq := h₂ J (i :: l) N (by simp only [List.length_cons] at *; omega) hJ hN
    refine ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, ?_⟩
    rw [cutWord, add_mul]
    exact (lpNorm_add_le hp.1 (by norm_num)).trans (add_le_add hp.2.2 hq.2.2)

private theorem cutWord_weak {d k : ℕ} {D : Set (Point d)}
    {J : List (Fin d) → Field d m}
    (hJ : ∀ w, w.length ≤ k → MemLp (J w) 2 (volume.restrict (D ∩ Metric.ball 0 1)))
    (hW : ∀ w, w.length < k → ∀ i, CoordWeak (D ∩ Metric.ball 0 1) i (J w) (J (i :: w)))
    (N : ℝ) (hN : ∀ w, w.length ≤ k → lpNorm (J w) 2 (volume.restrict (D ∩ Metric.ball 0 1)) ≤ N)
    (i : Fin d) (w : List (Fin d)) {a : Point d → ℝ} (hs : ContDiff ℝ ∞ a)
    (ha : tsupport a ⊆ Metric.ball 0 1) (l : List (Fin d)) (hl : w.length + l.length < k) :
    CoordWeak D i (cutWord J w a l) (cutWord J (w ++ [i]) a l) := by
  induction w generalizing a l with
  | nil =>
    exact coordWeak_product (hJ l (by simpa using hl.le))
      (hJ (i :: l) (by simpa using hl)) (hW l (by simpa using hl) i) hs ha
  | cons b w ih =>
    have hd : ContDiff ℝ ∞ (derivCoord b a) :=
      (hs.fderiv_right (by simp)).clm_apply (contDiff_const (c := basis b))
    have hb : tsupport (derivCoord b a) ⊆ Metric.ball 0 1 :=
      (tsupport_fderiv_apply_subset ℝ (basis b)).trans ha
    have hl₁ : w.length + l.length < k := by simp only [List.length_cons] at hl; omega
    have hl₂ : w.length + (b :: l).length < k := by simp only [List.length_cons] at *; omega
    obtain ⟨_, _, h₁⟩ := cutWord_bounds w hd hb
    obtain ⟨_, _, h₂⟩ := cutWord_bounds w hs ha
    obtain ⟨_, _, h₃⟩ := cutWord_bounds (w ++ [i]) hd hb
    obtain ⟨_, _, h₄⟩ := cutWord_bounds (w ++ [i]) hs ha
    exact coordWeak_add (h₁ J l N hl₁.le hJ hN).2.1 (h₂ J (b :: l) N hl₂.le hJ hN).2.1
      (h₃ J l N (by simp only [List.length_append, List.length_singleton]; omega) hJ hN).2.1
      (h₄ J (b :: l) N (by simp only [List.length_append, List.length_singleton]; omega) hJ hN).2.1
      (ih hd hb l hl₁) (ih hs ha (b :: l) hl₂)

private theorem cutWord_zero {d : ℕ} {J : List (Fin d) → Field d m}
    (w : List (Fin d)) {a : Point d → ℝ} (ha : tsupport a ⊆ Metric.ball 0 1)
    (l : List (Fin d)) {x : Point d} (hx : x ∉ Metric.ball 0 1) : cutWord J w a l x = 0 := by
  induction w generalizing a l with
  | nil =>
    have hz : a x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (ha h)
    simp [cutWord, hz]
  | cons i w ih =>
    have hp : tsupport (derivCoord i a) ⊆ Metric.ball 0 1 :=
      (tsupport_fderiv_apply_subset ℝ (basis i)).trans ha
    change cutWord J w (derivCoord i a) l x + cutWord J w a (i :: l) x = 0
    rw [ih hp l, ih ha (i :: l), add_zero]

private theorem reflect_bound {k : ℕ} {a : Fin k → ℝ} (ha : ∀ b, a b < 0)
    (ha' : ∀ b, 1 ≤ |a b|) (c : Fin k → ℝ) {u : Field (q + 1) m}
    (hu : MemLp u 2 (volume.restrict (posHalf q))) :
    lpNorm (reflectField ha c u) 2 volume ≤
      (1 + ∑ b, |c b|) * lpNorm u 2 (volume.restrict (posHalf q)) := by
  have hi : lpNorm ((posHalf q).indicator u) 2 volume =
      lpNorm u 2 (volume.restrict (posHalf q)) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict posHalf_open.measurableSet]
  have hm (b : Fin k) : MemLp (reflectTerm (ha b) (c b) u) 2 volume := by
    apply (memLp_indicator_iff_restrict negHalf_open.measurableSet).mpr
    apply MemLp.const_smul
    apply MemLp.comp_of_map _ (scaleLast q (a b) (ha b).ne).continuous.measurable.aemeasurable
    rw [scaleLast_restrict (ha b)]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  calc
    _ ≤ lpNorm ((posHalf q).indicator u) 2 volume +
        lpNorm (∑ b, reflectTerm (ha b) (c b) u) 2 volume :=
      lpNorm_add_le ((memLp_indicator_iff_restrict posHalf_open.measurableSet).mpr hu) (by norm_num)
    _ ≤ lpNorm u 2 (volume.restrict (posHalf q)) +
        ∑ b, |c b| * lpNorm u 2 (volume.restrict (posHalf q)) := by
      rw [hi]
      gcongr
      exact (lpNorm_sum_le (s := Finset.univ) (fun b _ => hm b) (by norm_num)).trans
        (Finset.sum_le_sum (fun b _ => reflectTerm_norm (ha b) (ha' b) (c b) hu))
    _ = _ := by rw [add_mul, one_mul, Finset.sum_mul]

private theorem reflect_zero {k : ℕ} {a : Fin k → ℝ} (ha : ∀ b, a b < 0)
    (ha' : ∀ b, 1 ≤ |a b|) (c : Fin k → ℝ) {u : Field (q + 1) m}
    (hu : ∀ x ∉ Metric.ball 0 1, u x = 0) {x : Point (q + 1)}
    (hx : x ∉ Metric.ball 0 1) :
    reflectField ha c u x = 0 := by
  have hp : (posHalf q).indicator u x = 0 := by
    by_cases h : x ∈ posHalf q <;> simp [h, hu x hx]
  have hn (b : Fin k) : reflectTerm (ha b) (c b) u x = 0 := by
    have hnot : scaleLast q (a b) (ha b).ne x ∉ Metric.ball 0 1 := by
      intro h
      simp only [Metric.mem_ball, dist_zero_right] at h hx
      exact hx ((scaleLast_norm (ha b).ne (ha' b) x).trans_lt h)
    by_cases h : x ∈ negHalf q <;> simp [reflectTerm, h, hu _ hnot]
  simp [reflectField, hp, hn]

private def capBump (d : ℕ) : ContDiffBump (0 : Point d) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem capBump_support (d : ℕ) : tsupport (capBump d : Point d → ℝ) ⊆ Metric.ball 0 1 := by
  rw [(capBump d).tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num [capBump])

private theorem whole_jet {d k : ℕ} (G : List (Fin d) → Field d m)
    (hm : ∀ w, w.length ≤ k → MemLp (G w) 2 volume)
    (hi : ∀ w, w.length ≤ k → Integrable (G w) volume)
    (hw : ∀ w, w.length < k → ∀ i, CoordWeak univ i (G w) (G (i :: w))) :
    HasWeakJet k univ (G []) G := by
  refine ⟨Filter.EventuallyEq.rfl, fun w h => by simpa only [Measure.restrict_univ] using hm w h, ?_⟩
  intro w h
  have hl (i : Fin d) : (i :: w).length ≤ k := by simpa using h
  apply coordWeak_hasWeakGradient (g := fun i => G (i :: w))
  · simpa only [Measure.restrict_univ] using hm w h.le
  · intro i
    simpa only [Measure.restrict_univ] using hm (i :: w) (hl i)
  · simpa only [Measure.restrict_univ] using hi w h.le
  · intro i
    simpa only [Measure.restrict_univ] using hi (i :: w) (hl i)
  · exact hw w h

private theorem reflect_jet {k : ℕ} (c : Fin k → ℝ)
    (hmom : ∀ b < k, ∑ i, c i * reflectionNode i ^ b = 1)
    (hneg : ∀ b : Fin k, reflectionNode b < 0) (hAbs : ∀ b : Fin k, 1 ≤ |reflectionNode b|)
    (G : List (Fin (q + 1)) → Field (q + 1) m) (B : ℝ)
    (hG : ∀ w, w.length ≤ k → MemLp (G w) 2 (volume.restrict (posHalf q)) ∧
      Integrable (G w) (volume.restrict (posHalf q)) ∧ lpNorm (G w) 2 (volume.restrict (posHalf q)) ≤ B)
    (hGw : ∀ w, w.length < k → ∀ i, CoordWeak (posHalf q) i (G w) (G (i :: w)))
    (hGz : ∀ w, ∀ x ∉ Metric.ball 0 1, G w x = 0) :
    ∃ V : List (Fin (q + 1)) → Field (q + 1) m, HasWeakJet k univ (V []) V ∧
      EqOn (V []) (G []) (posHalf q) ∧ ∀ w, w.length ≤ k →
        EqOn (V w) 0 (Metric.ball 0 1)ᶜ ∧
        lpNorm (V w) 2 volume ≤ (1 + ∑ b, |c b| * |reflectionNode b| ^ k) * B := by
  classical
  let M := 1 + ∑ b, |c b| * |reflectionNode b| ^ k
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let count (w : List (Fin (q + 1))) := w.count (Fin.last q)
  let C (w : List (Fin (q + 1))) (b : Fin k) := c b * reflectionNode b ^ count w
  let V (w : List (Fin (q + 1))) := reflectField hneg (C w) (G w)
  have hmem w hw : MemLp (V w) 2 volume :=
    reflect_memLp hneg (C w) (G w) 2 (hG w hw).1
  have hint w hw : Integrable (V w) volume :=
    memLp_one_iff_integrable.mp (reflect_memLp hneg (C w) (G w) 1
      (memLp_one_iff_integrable.mpr (hG w hw).2.1))
  have hcoord (w : List (Fin (q + 1))) (hw : w.length < k) (i : Fin (q + 1)) :
      CoordWeak univ i (V w) (V (i :: w)) := by
    have he : (fun b => C w b * lastFactor q (reflectionNode b) i) = C (i :: w) := by
      funext b
      by_cases h : i = Fin.last q
      · subst i
        simp [C, count, lastFactor, pow_succ, mul_assoc]
      · simp [C, count, lastFactor, h]
    change CoordWeak univ i (reflectField hneg (C w) (G w))
      (reflectField hneg (C (i :: w)) (G (i :: w)))
    rw [← he]
    exact reflect_weak hneg (C w) i (hG w hw.le).2.1
      (hG (i :: w) (by simpa using hw)).2.1 (hGw w hw i)
      (fun _ => hmom (count w) ((List.count_le_length).trans_lt hw))
  refine ⟨V, whole_jet V hmem hint hcoord, ?_, ?_⟩
  · intro x hp
    have hn : x ∉ negHalf q := by
      intro h
      exact (not_lt_of_ge (le_of_lt (show 0 < x (Fin.last q) from hp)))
        (show x (Fin.last q) < 0 from h)
    simp [V, reflectField, reflectTerm, hp, hn]
  · intro w hw
    refine ⟨fun x hx => reflect_zero hneg hAbs (C w) (hGz w) hx, ?_⟩
    have hsum : 1 + ∑ b, |C w b| ≤ M := by
      dsimp [M, C]
      gcongr with b _
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hAbs b)
        (List.count_le_length.trans hw)) (abs_nonneg _)
    exact (reflect_bound hneg hAbs (C w) (hG w hw).1).trans
      (mul_le_mul hsum (hG w hw).2.2 lpNorm_nonneg hM)

/-- A finite scaled reflection of the localized weak jets preserves all the weak successors. -/
public theorem FlatJetExtend.proof : FlatJetExtend.Stmt := by
  intro q flat k
  classical
  let a := capBump (q + 1)
  have ha : tsupport (a : Point (q + 1) → ℝ) ⊆ Metric.ball 0 1 := capBump_support _
  have hs : ContDiff ℝ ∞ (a : Point (q + 1) → ℝ) := a.contDiff
  choose A _Apos Aprop using fun w : List (Fin (q + 1)) => cutWord_bounds w hs ha
  have hfinite : {w : List (Fin (q + 1)) | w.length ≤ k}.Finite := List.finite_length_le _ _
  obtain ⟨A₀, hA₀⟩ := (hfinite.image A).bddAbove
  let A' := max A₀ 1
  have hA' (w : List (Fin (q + 1))) (hw : w.length ≤ k) : A w ≤ A' :=
    (hA₀ ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  obtain ⟨c, hmom⟩ := reflection_moments k
  have hneg (b : Fin k) : reflectionNode b < 0 := neg_lt_zero.mpr (by positivity)
  have hAbs (b : Fin k) : 1 ≤ |reflectionNode b| := by
    rw [reflectionNode, abs_neg, abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  let M := 1 + ∑ b, |c b| * |reflectionNode b| ^ k
  have hMone : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hM : 0 < M := zero_lt_one.trans_le hMone
  refine ⟨M * A', mul_pos hM (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), ?_⟩
  intro m u J N D K hN hJ H
  let G (w : List (Fin (q + 1))) := cutWord J w.reverse a []
  have hJmem : ∀ w, w.length ≤ k → MemLp (J w) 2 (volume.restrict (D ∩ Metric.ball 0 1)) := hJ.2.1
  have hJnorm (w : List (Fin (q + 1))) (hw : w.length ≤ k) :
      lpNorm (J w) 2 (volume.restrict (D ∩ Metric.ball 0 1)) ≤ N := by
    simpa [normLp, exponent] using H w hw
  have hJweak (w : List (Fin (q + 1))) (hw : w.length < k) (i : Fin (q + 1)) :
      CoordWeak (D ∩ Metric.ball 0 1) i (J w) (J (i :: w)) := by
    intro φ hφ
    have hh := (hJ.2.2 w hw).2.2 i φ hφ
    exact hh.2.2
  have hG (w : List (Fin (q + 1))) (hw : w.length ≤ k) :
      MemLp (G w) 2 (volume.restrict D) ∧ Integrable (G w) (volume.restrict D) ∧
      lpNorm (G w) 2 (volume.restrict D) ≤ A' * N := by
    have h := Aprop w.reverse J [] N (by simpa using hw) hJmem hJnorm
    exact ⟨h.1, h.2.1, h.2.2.trans
      (mul_le_mul_of_nonneg_right (hA' w.reverse (by simpa using hw)) hN)⟩
  have hGw (w : List (Fin (q + 1))) (hw : w.length < k) (i : Fin (q + 1)) :
      CoordWeak D i (G w) (G (i :: w)) := by
    simpa only [G, List.reverse_cons] using cutWord_weak hJmem hJweak N hJnorm i w.reverse hs ha []
      (by simpa using hw)
  have hGz (w : List (Fin (q + 1))) {x : Point (q + 1)} (hx : x ∉ Metric.ball 0 1) :
      G w x = 0 := cutWord_zero w.reverse ha [] hx
  have hsmall : G [] =ᵐ[volume.restrict (D ∩ Metric.ball 0 (1 / 2))] u := by
    have hsub : D ∩ Metric.ball (0 : Point (q + 1)) (1 / 2) ⊆ D ∩ Metric.ball 0 1 :=
      inter_subset_inter_right D (Metric.ball_subset_ball (by norm_num))
    have hDmeas : MeasurableSet D := by
      cases flat
      · exact posHalf_open.measurableSet
      · exact MeasurableSet.univ
    filter_upwards [ae_restrict_mem (hDmeas.inter Metric.isOpen_ball.measurableSet),
      ae_mono (Measure.restrict_mono hsub le_rfl) hJ.1] with x hx hh
    have hx' := a.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)
    simp [G, cutWord, hx', hh]
  have hball : Metric.ball (0 : Point (q + 1)) 1 ⊆ Metric.closedBall 0 2 :=
    (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)).trans Metric.ball_subset_closedBall
  cases flat with
  | true =>
    have hD : D = univ := rfl
    have hmem (w : List (Fin (q + 1))) (hw : w.length ≤ k) : MemLp (G w) 2 volume := by
      simpa only [hD, Measure.restrict_univ] using (hG w hw).1
    have hint (w : List (Fin (q + 1))) (hw : w.length ≤ k) : Integrable (G w) volume := by
      simpa only [hD, Measure.restrict_univ] using (hG w hw).2.1
    have hcoord : ∀ w, w.length < k → ∀ i, CoordWeak univ i (G w) (G (i :: w)) := by
      simpa only [hD] using hGw
    refine ⟨G [], G, whole_jet G hmem hint hcoord, hsmall, ?_⟩
    intro w hw
    refine ⟨(ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl).mono
      (fun x hx => hGz w (fun hb => hx (hball hb))), ?_⟩
    have hb := (hG w hw).2.2
    rw [hD, Measure.restrict_univ] at hb
    have hApos : 0 ≤ A' := zero_le_one.trans (le_max_right _ _)
    have hmul : A' * N ≤ (M * A') * N := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hApos hN) hMone
    simpa [normLp, exponent] using hb.trans hmul
  | false =>
    obtain ⟨V, hjet, heq, hV⟩ := reflect_jet c hmom hneg hAbs G (A' * N)
      hG hGw (fun w _ hx => hGz w hx)
    refine ⟨V [], V, hjet, ?_, ?_⟩
    · have hDmeas : MeasurableSet (D ∩ Metric.ball 0 (1 / 2)) :=
        posHalf_open.measurableSet.inter Metric.isOpen_ball.measurableSet
      have hp : V [] =ᵐ[volume.restrict (D ∩ Metric.ball 0 (1 / 2))] G [] :=
        (ae_restrict_mem hDmeas).mono fun x hx => heq hx.1
      exact hp.trans hsmall
    · intro w hw
      exact ⟨(ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl).mono
        (fun x hx => (hV w hw).1 (fun hb => hx (hball hb))), by
          simpa [normLp, exponent, M, mul_assoc] using (hV w hw).2⟩

end BoundaryLayers
