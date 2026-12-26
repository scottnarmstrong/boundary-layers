/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Weights
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ContDiff Topology
namespace BoundaryLayers

variable {d m : ℕ}

private theorem kernel_apply (A : Coeff d m) (k : PhaseMode d) (x : PhaseGrad d m)
    (a : Fin d × Fin m) :
    phaseKernel A k x a = ∑ b : Fin d × Fin m,
      cellCoeff (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) k * x b := by
  unfold phaseKernel
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

private theorem complex_elliptic (A : Coeff d m) {ell : ℝ} (hA : Elliptic ell A)
    (y : Point d) (u : Fin d × Fin m → ℂ) :
    ell * (∑ a, ‖u a‖ ^ 2) ≤
      (∑ a, (starRingEnd ℂ) (u a) * ∑ b, (A y a.1 b.1 a.2 b.2 : ℂ) * u b).re := by
  have hr := (hA.2 y (fun i α => (u (i, α)).re)).1
  have hi := (hA.2 y (fun i α => (u (i, α)).im)).1
  have hn : (∑ a : Fin d × Fin m, ‖u a‖ ^ 2) =
      gradientNormSq (fun i α => (u (i, α)).re) +
      gradientNormSq (fun i α => (u (i, α)).im) := by
    simp only [gradientNormSq, Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro α _
    ring
  have he : (∑ a, (starRingEnd ℂ) (u a) * ∑ b, (A y a.1 b.1 a.2 b.2 : ℂ) * u b).re =
      energyForm A y (fun i α => (u (i, α)).re) +
      energyForm A y (fun i α => (u (i, α)).im) := by
    simp only [energyForm, Finset.mul_sum, Complex.re_sum] -- expand below
    rw [← Finset.sum_add_distrib]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro β _
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hn, he, mul_add]
  exact add_le_add hr hi

private def poly (S : Finset (PhaseMode d)) (v : PhaseMode d → ℂ) (y : Point d) : ℂ :=
  ∑ j ∈ S, v j * cellCharacter j y

private theorem poly_spec (S : Finset (PhaseMode d)) (v : PhaseMode d → ℂ) :
    TorusSmooth (poly S v) ∧ ∀ k, cellCoeff (poly S v) k = if k ∈ S then v k else 0 := by
  classical
  let c : PhaseMode d → ℂ := fun k => if k ∈ S then v k else 0
  have hc (r : ℕ) : Summable (fun k => cellWeight k ^ r * ‖c k‖) :=
    summable_of_ne_finset_zero (s := S) (fun k hk => by simp [c, hk])
  have h := TorusFourierSynthesis.proof d c hc
  have heq : (fun y : Point d => ∑' k, c k * cellCharacter k y) = poly S v := by
    funext y
    rw [tsum_eq_sum (s := S) (fun k hk => by simp [c, hk])]
    exact Finset.sum_congr rfl (fun k hk => by simp [c, hk])
  simpa only [heq, c] using And.intro h.1 h.2.1

private theorem integrable_smooth {u : Point d → ℂ} (hu : TorusSmooth u) :
    Integrable u (torus d) := (TorusSmoothData.proof d u hu).1 [] |>.2

private theorem smooth_mul {u v : Point d → ℂ} (hu : TorusSmooth u) (hv : TorusSmooth v) :
    TorusSmooth (fun y => u y * v y) :=
  ⟨hu.1.mul hv.1, fun y z => by simp only [hu.2 y z, hv.2 y z]⟩

private theorem poly_pair (S : Finset (PhaseMode d)) (v : PhaseMode d → ℂ)
    {g : Point d → ℂ} (hg : TorusSmooth g) :
    (∫ y, (starRingEnd ℂ) (poly S v y) * g y ∂torus d) =
      ∑ j ∈ S, (starRingEnd ℂ) (v j) * cellCoeff g j := by
  classical
  have heq (y : Point d) : (starRingEnd ℂ) (poly S v y) * g y =
      ∑ j ∈ S, (starRingEnd ℂ) (v j) * (cellCharacter (-j) y * g y) := by
    simp only [poly, map_sum, map_mul, Finset.sum_mul, cellCharacter,
      UnitAddTorus.mFourier_neg, mul_assoc]
  simp_rw [heq]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, cellCoeff, average]
  · intro j _
    exact (integrable_smooth (smooth_mul (TorusCharacterCalc.proof d (-j)).1 hg)).const_mul _

private theorem coeff_poly_mul (S : Finset (PhaseMode d)) (v : PhaseMode d → ℂ)
    {a : Point d → ℂ} (ha : TorusSmooth a) (k : PhaseMode d) :
    cellCoeff (fun y => a y * poly S v y) k = ∑ j ∈ S, cellCoeff a (k-j) * v j := by
  classical
  have heq (y : Point d) : cellCharacter (-k) y * (a y * poly S v y) =
      ∑ j ∈ S, (cellCharacter (-(k-j)) y * a y) * v j := by
    simp only [poly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h : cellCharacter (-(k-j)) y = cellCharacter (-k) y * cellCharacter j y := by
      rw [show -(k-j) = -k+j by abel]
      exact UnitAddTorus.mFourier_add
    rw [h]
    ring
  simp only [cellCoeff, average, heq]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
  · intro j _
    exact (integrable_smooth (smooth_mul (TorusCharacterCalc.proof d (-(k-j))).1 ha)).mul_const _

private theorem smooth_entry (A : Coeff d m) (hA : SmoothCoefficients A)
    (a b : Fin d × Fin m) : TorusSmooth (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (hA.2 _ _ _ _), ?_⟩
  intro y z
  simp only [hA.1 y z]

private theorem integrable_cont {E : Type*} [NormedAddCommGroup E]
    {f : Point d → E} (hf : Continuous f) : Integrable f (torus d) := by
  let K : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact := hK.image (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ))
  exact (hf.continuousOn.integrableOn_compact hcompact).mono_set
    (fun x hx => ⟨fun i => x i, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩)

private theorem finite_accretive (A : Coeff d m) {ell : ℝ} (he : Elliptic ell A)
    (hA : SmoothCoefficients A)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hL : ∀ j k x, L (lp.single 2 j x) k = phaseKernel A (k-j) x)
    (S : Finset (PhaseMode d)) (x : PhaseSeq d (PhaseGrad d m)) :
    let z := ∑ j ∈ S, lp.single 2 j (x j)
    ell * ‖z‖ ^ 2 ≤ (inner ℂ z (L z)).re := by
  classical
  let z := ∑ j ∈ S, lp.single 2 j (x j)
  let U (a : Fin d × Fin m) := poly S (fun k => x k a)
  let V (a : Fin d × Fin m) (y : Point d) :=
    ∑ b : Fin d × Fin m, (A y a.1 b.1 a.2 b.2 : ℂ) * U b y
  have hU a := (poly_spec S (fun k => x k a))
  have hprod (a b : Fin d × Fin m) := smooth_mul (smooth_entry A hA a b) (hU b).1
  have hV (a : Fin d × Fin m) : TorusSmooth (V a) := by
    refine ⟨ContDiff.sum (fun b _ => (hprod a b).1), ?_⟩
    intro y l
    exact Finset.sum_congr rfl (fun b _ => (hprod a b).2 y l)
  have hcoef (k : PhaseMode d) (a : Fin d × Fin m) : cellCoeff (V a) k = L z k a := by
    have hv (y : Point d) : cellCharacter (-k) y * V a y =
        ∑ b : Fin d × Fin m, cellCharacter (-k) y * ((A y a.1 b.1 a.2 b.2 : ℂ) * U b y) := by
      simp only [V, Finset.mul_sum]
    unfold cellCoeff average
    simp_rw [hv]
    rw [integral_finsetSum]
    · change (∑ b, cellCoeff (fun y => (A y a.1 b.1 a.2 b.2 : ℂ) * U b y) k) = _
      simp only [U, coeff_poly_mul S _ (smooth_entry A hA a _)]
      simp only [z, map_sum, lp.coeFn_sum, Finset.sum_apply, hL, WithLp.ofLp_sum, Finset.sum_apply, kernel_apply]
      exact Finset.sum_comm
    · intro b _
      exact integrable_smooth (smooth_mul (TorusCharacterCalc.proof d (-k)).1 (hprod a b))
  have hnorm : (∫ y, ∑ a : Fin d × Fin m, ‖U a y‖ ^ 2 ∂torus d) = ‖z‖ ^ 2 := by
    rw [integral_finsetSum]
    · have hzsum : ‖z‖ ^ 2 = ∑ k ∈ S, ‖x k‖ ^ 2 := by
        simpa [z, Real.rpow_natCast] using
          (lp.norm_sum_single (p := 2) (by norm_num) (fun k => x k) S)
      rw [hzsum]
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      change average (fun y => ‖U a y‖ ^ 2) = _
      rw [← (TorusParseval.proof d (U a) (hU a).1).2.tsum_eq]
      rw [tsum_eq_sum (s := S)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hc : cellCoeff (U a) k = if k ∈ S then x k a else 0 := (hU a).2 k
        rw [hc, ite_eq_left hk]
      · intro k hk
        have hc : cellCoeff (U a) k = if k ∈ S then x k a else 0 := (hU a).2 k
        rw [hc, ite_eq_right hk]
        simp
    · intro a _
      exact (TorusParseval.proof d (U a) (hU a).1).1
  have hpair : (∫ y, ∑ a : Fin d × Fin m, (starRingEnd ℂ) (U a y) * V a y ∂torus d) =
      inner ℂ z (L z) := by
    rw [integral_finsetSum]
    · simp only [U, poly_pair S _ (hV _), hcoef]
      change _ = inner ℂ (∑ k ∈ S, lp.single 2 k (x k)) (L z)
      rw [sum_inner]
      simp only [lp.inner_single_left, PiLp.inner_apply, RCLike.inner_apply']
      exact Finset.sum_comm
    · intro a _
      exact integrable_cont ((Complex.continuous_conj.comp (hU a).1.1.continuous).mul (hV a).1.continuous)
  have hi : Integrable (fun y => ∑ a : Fin d × Fin m, (starRingEnd ℂ) (U a y) * V a y) (torus d) :=
    integrable_finsetSum _ (fun a _ => integrable_cont
      ((Complex.continuous_conj.comp (hU a).1.1.continuous).mul (hV a).1.continuous))
  have hj : Integrable (fun y => ∑ a : Fin d × Fin m, ‖U a y‖ ^ 2) (torus d) :=
    integrable_finsetSum _ (fun a _ => (TorusParseval.proof d (U a) (hU a).1).1)
  change ell * ‖z‖ ^ 2 ≤ (inner ℂ z (L z)).re
  rw [← hnorm, ← hpair, ← integral_const_mul]
  change _ ≤ RCLike.re (K := ℂ) _
  rw [← integral_re hi]
  exact integral_mono (hj.const_mul ell) hi.re (fun y => complex_elliptic A he y (fun a => U a y))

private theorem unweighted_accretive (A : Coeff d m) {ell : ℝ} (he : Elliptic ell A)
    (hA : SmoothCoefficients A)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hL : ∀ j k x, L (lp.single 2 j x) k = phaseKernel A (k-j) x) :
    ∀ x, ell * ‖x‖ ^ 2 ≤ (inner ℂ x (L x)).re := by
  intro x
  have h := lp.hasSum_single (p := 2) (by norm_num) x
  exact le_of_tendsto_of_tendsto
    ((continuous_const.mul (continuous_norm.pow 2)).tendsto x |>.comp h)
    ((Complex.continuous_re.comp (continuous_id.inner L.continuous)).tendsto x |>.comp h)
    (Filter.Eventually.of_forall (fun S => finite_accretive A he hA L hL S x))

private theorem lp_sq (x : PhaseSeq d (PhaseGrad d m)) :
    ‖x‖ ^ 2 = ∑' k, ‖x k‖ ^ 2 := by
  simpa [Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

private def shiftEquiv (l : PhaseMode d) : PhaseMode d ≃ PhaseMode d where
  toFun k := k - l
  invFun k := k + l
  left_inv k := sub_add_cancel k l
  right_inv k := add_sub_cancel_right k l

private def shifted (l : PhaseMode d) (x : PhaseSeq d (PhaseGrad d m)) :
    PhaseSeq d (PhaseGrad d m) := by
  refine ⟨fun k => x (k-l), ?_⟩
  apply memℓp_gen
  exact (shiftEquiv l).summable_iff.mpr ((lp.memℓp x).summable (by norm_num))

private theorem norm_shifted (l : PhaseMode d) (x : PhaseSeq d (PhaseGrad d m)) :
    ‖shifted l x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_sq, lp_sq]
  exact (shiftEquiv l).tsum_eq (fun k => ‖x k‖ ^ 2)

private def shiftArray (l : PhaseMode d)
    (B : PhaseMode d → PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C)
    (x : PhaseSeq d (PhaseGrad d m)) : PhaseSeq d (PhaseGrad d m) := by
  refine ⟨fun k => B k (x (k-l)), ?_⟩
  apply (lp.memℓp (C • shifted l x)).mono'
  intro k
  change ‖B k (x (k-l))‖ ≤ ‖C • x (k-l)‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
  exact (B k).le_of_opNorm_le (hB k) _

private def shiftTerm (l : PhaseMode d)
    (B : PhaseMode d → PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m) :=
  LinearMap.mkContinuous
    { toFun := shiftArray l B C hC hB
      map_add' := fun x y => by apply lp.ext; funext k; exact map_add (B k) (x (k-l)) (y (k-l))
      map_smul' := fun c x => by apply lp.ext; funext k; exact map_smul (B k) c (x (k-l)) }
    C (fun x => by
      calc
        ‖shiftArray l B C hC hB x‖ ≤ ‖C • shifted l x‖ := by
          apply lp.norm_mono (by norm_num)
          intro k
          change ‖B k (x (k-l))‖ ≤ ‖C • x (k-l)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
          exact (B k).le_of_opNorm_le (hB k) _
        _ = C * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, norm_shifted])

private theorem shiftTerm_apply (l : PhaseMode d)
    (B : PhaseMode d → PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C)
    (x : PhaseSeq d (PhaseGrad d m)) (k : PhaseMode d) :
    shiftTerm l B C hC hB x k = B k (x (k-l)) := rfl

private theorem shiftTerm_norm (l : PhaseMode d)
    (B : PhaseMode d → PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖shiftTerm l B C hC hB‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖shiftArray l B C hC hB x‖ ≤ C * ‖x‖
  calc
    ‖shiftArray l B C hC hB x‖ ≤ ‖C • shifted l x‖ := by
      apply lp.norm_mono (by norm_num)
      intro k
      change ‖B k (x (k-l))‖ ≤ ‖C • x (k-l)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact (B k).le_of_opNorm_le (hB k) _
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, norm_shifted]
private theorem lattice_sub (k j : PhaseMode d) : lattice (k-j) = lattice k - lattice j := by
  ext i
  exact Int.cast_sub (k i) (j i)

private theorem pow_ratio_diff (n : ℕ) {r D W : ℝ}
    (hr : 0 ≤ r) (hW : 1 ≤ W) (hrW : r ≤ W) (hD : 0 ≤ D) (h : |r-1| ≤ D) :
    |r^n-1| ≤ n * D * W^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show r^n*r-1 = (r^n-1)*r+(r-1) by ring]
    calc
      _ ≤ |(r^n-1)*r| + |r-1| := abs_add_le ..
      _ ≤ (n * D * W^n) * W + D := by
        rw [abs_mul, abs_of_nonneg hr]
        gcongr
      _ ≤ (n.succ : ℝ) * D * W^(n+1) := by
        have hw : 1 ≤ W^(n+1) := one_le_pow₀ hW
        have hd : D ≤ D * W^(n+1) := by nlinarith
        rw [Nat.cast_succ, pow_succ] at *
        nlinarith

private theorem ratio_base_diff {eps : ℝ} (he : 0 ≤ eps) (k j : PhaseMode d) :
    |(1+eps*‖lattice k‖)/(1+eps*‖lattice j‖)-1| ≤ eps*‖lattice (k-j)‖ := by
  have hb : 1 ≤ 1+eps*‖lattice j‖ := by linarith [mul_nonneg he (norm_nonneg (lattice j))]
  have hbp : 0 < 1+eps*‖lattice j‖ := by linarith
  rw [div_sub_one hbp.ne', show 1+eps*‖lattice k‖-(1+eps*‖lattice j‖) =
    eps*(‖lattice k‖-‖lattice j‖) by ring, abs_div, abs_mul, abs_of_nonneg he,
    abs_of_pos hbp, div_le_iff₀ hbp]
  have h := abs_norm_sub_norm_le (lattice k) (lattice j)
  rw [← lattice_sub] at h
  calc
    eps * |‖lattice k‖ - ‖lattice j‖| ≤ eps * ‖lattice (k-j)‖ := mul_le_mul_of_nonneg_left h he
    _ ≤ eps * ‖lattice (k-j)‖ * (1 + eps * ‖lattice j‖) := by nlinarith [mul_nonneg he (norm_nonneg (lattice (k-j)))]

private theorem ratio_diff {eps : ℝ} (he : 0 ≤ eps) (he1 : eps ≤ 1) (s : ℤ)
    (k j : PhaseMode d) :
    |phaseWeight eps s k / phaseWeight eps s j - 1| ≤
      (s.natAbs : ℝ) * eps * cellWeight (k-j)^(s.natAbs+1) := by
  have hn (l : PhaseMode d) : 0 < 1+eps*‖lattice l‖ := by positivity
  have hW : 1 ≤ cellWeight (k-j) := by unfold cellWeight; linarith [norm_nonneg (lattice (k-j))]
  have hmain (l t : PhaseMode d) (hnorm : ‖lattice (l-t)‖ = ‖lattice (k-j)‖) (n : ℕ) :
      |((1+eps*‖lattice l‖)/(1+eps*‖lattice t‖))^n-1| ≤
        (n : ℝ)*eps*cellWeight (k-j)^(n+1) := by
    have hd := ratio_base_diff he l t
    rw [hnorm] at hd
    have hr : 0 ≤ (1+eps*‖lattice l‖)/(1+eps*‖lattice t‖) := by positivity
    have hrW : (1+eps*‖lattice l‖)/(1+eps*‖lattice t‖) ≤ cellWeight (k-j) := by
      have h := (le_abs_self _).trans hd
      unfold cellWeight
      nlinarith [mul_le_mul_of_nonneg_right he1 (norm_nonneg (lattice (k-j)))]
    refine (pow_ratio_diff n hr hW hrW (mul_nonneg he (norm_nonneg _)) hd).trans ?_
    rw [pow_succ]
    have hb : ‖lattice (k-j)‖ ≤ cellWeight (k-j) := by unfold cellWeight; linarith
    calc
      (n : ℝ)*(eps*‖lattice (k-j)‖)*cellWeight (k-j)^n ≤
          (n : ℝ)*(eps*cellWeight (k-j))*cellWeight (k-j)^n := by gcongr
      _ = _ := by ring
  cases s with
  | ofNat n =>
    change |(1+eps*‖lattice k‖)^n / (1+eps*‖lattice j‖)^n-1| ≤ _
    rw [← div_pow]
    exact hmain k j rfl n
  | negSucc n =>
    simp only [phaseWeight, zpow_negSucc, Int.natAbs_negSucc, inv_div_inv, ← div_pow]
    apply hmain j k _ (n+1)
    rw [lattice_sub, lattice_sub, norm_sub_rev]

-- Coordinate words as in BoundaryLayers/Proofs/Cell/HigherBounds/HigherBounds.lean.
private theorem word_apply (w : List (Fin d)) {f : Point d → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : Point d) :
    cellDerivs w f x = iteratedFDeriv ℝ w.length f x (fun j => basis w[j]) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    have hs : ContDiff ℝ ∞ (iteratedFDeriv ℝ w.length f) :=
      hf.iteratedFDeriv_right (by simp)
    have hd := hs.differentiable (by simp) x
    have ht : Fin.tail (fun j : Fin (w.length + 1) => basis (i :: w)[j]) =
        fun j : Fin w.length => basis w[j] := by
      funext j
      rfl
    change derivCoord i (cellDerivs w f) x =
      iteratedFDeriv ℝ (w.length + 1) f x (fun j => basis (i :: w)[j])
    rw [hd.iteratedFDeriv_succ_apply_left', ht, ← funext (fun y => ih y)]
    rfl

private theorem entry_jet (A : Coeff d m) (hA : SmoothCoefficients A) {r : ℕ} {M : ℝ}
    (hb : CoefficientBound r M A) (a b : Fin d × Fin m) :
    CellJetBound r M (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) := by
  let f : Point d → ℂ := fun y => (A y a.1 b.1 a.2 b.2 : ℂ)
  have hf : TorusSmooth f := smooth_entry A hA a b
  intro w hw x
  obtain ⟨y, hy, l, rfl⟩ := TorusCellRepresentative.proof d x
  change ‖cellDerivs w f (y + lattice l)‖ ≤ M
  rw [((TorusSmoothData.proof d f hf).1 w).1.2 y l, word_apply w hf.1]
  have hn := (iteratedFDeriv ℝ w.length f y).le_opNorm (fun j => basis w[j])
  have hnorm : ‖iteratedFDeriv ℝ w.length f y‖ =
      ‖iteratedFDeriv ℝ w.length (fun z => A z a.1 b.1 a.2 b.2) y‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hA.2 _ _ _ _).contDiffAt (by simp)
  exact (by simpa [basis, PiLp.norm_single] using hn :
    ‖iteratedFDeriv ℝ w.length f y (fun j => basis w[j])‖ ≤ ‖iteratedFDeriv ℝ w.length f y‖).trans
    (hnorm ▸ hb w.length hw y hy a.1 b.1 a.2 b.2)

private theorem norm_block_le_sum (x : PhaseGrad d m) : ‖x‖ ≤ ∑ a, ‖x a‖ := by
  classical
  let y (a : Fin d × Fin m) : PhaseGrad d m := PiLp.single 2 a (x a)
  have hx : (∑ a, y a) = x := by
    ext a
    simp [y, WithLp.ofLp_sum, Finset.sum_apply]
  have h := norm_sum_le Finset.univ y
  rw [hx] at h
  simpa only [y, PiLp.norm_single] using h

private theorem kernel_norm_bound (A : Coeff d m) (k : PhaseMode d) :
    ‖phaseKernel A k‖ ≤ ∑ a : Fin d × Fin m, ∑ b : Fin d × Fin m,
      ‖cellCoeff (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (norm_block_le_sum (phaseKernel A k x)).trans ?_
  simp only [kernel_apply, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro b _
  rw [norm_mul]
  gcongr
  exact PiLp.norm_apply_le x b

private theorem kernel_decay (d p : ℕ) : ∃ C > 0, ∀ (m : ℕ) (M : ℝ),
    0 ≤ M → ∀ A : Coeff d m, SmoothCoefficients A → CoefficientBound (p+d+2) M A →
    Summable (fun k => cellWeight k^p * ‖phaseKernel A k‖) ∧
    ∑' k, cellWeight k^p * ‖phaseKernel A k‖ ≤ (Fintype.card (Fin d × Fin m) : ℝ)^2 * (C*M) := by
  obtain ⟨C, hC, hdec⟩ := TorusFourierDecay.proof d p
  refine ⟨C, hC, ?_⟩
  intro m M hM A hA hb
  let f (a b : Fin d × Fin m) (k : PhaseMode d) :=
    cellWeight k ^ p * ‖cellCoeff (fun y => (A y a.1 b.1 a.2 b.2 : ℂ)) k‖
  have hf (a b : Fin d × Fin m) : Summable (f a b) ∧ ∑' k, f a b k ≤ C*M :=
    hdec _ M (smooth_entry A hA a b) (entry_jet A hA hb a b)
  have hs : Summable (fun k => ∑ a, ∑ b, f a b k) :=
    summable_sum fun a _ => summable_sum fun b _ => (hf a b).1
  have hle (k : PhaseMode d) : cellWeight k^p * ‖phaseKernel A k‖ ≤ ∑ a, ∑ b, f a b k := by
    simp only [f, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (kernel_norm_bound A k) (by unfold cellWeight; positivity)
  have hsum := hs.of_nonneg_of_le (fun k => by unfold cellWeight; positivity : ∀ k,
    0 ≤ cellWeight k^p * ‖phaseKernel A k‖) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun b _ => (hf a b).1)]
  simp_rw [Summable.tsum_finsetSum (fun b _ => (hf _ b).1)]
  calc
    _ ≤ ∑ _a : Fin d × Fin m, ∑ _b : Fin d × Fin m, C*M :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (hf a b).2
    _ = _ := by simp; ring

-- An absolutely convergent sum of shifted bounded block maps.
private theorem sum_shift
    (B : PhaseMode d → PhaseMode d → PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (C : PhaseMode d → ℝ) (hC : ∀ l, 0 ≤ C l) (hB : ∀ l k, ‖B l k‖ ≤ C l)
    (hs : Summable C) :
    ∃ L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m),
      ‖L‖ ≤ ∑' l, C l ∧ ∀ j k x, L (lp.single 2 j x) k = B (k-j) k x := by
  classical
  let T (l : PhaseMode d) := shiftTerm l (B l) (C l) (hC l) (hB l)
  have ht (l : PhaseMode d) : ‖T l‖ ≤ C l := shiftTerm_norm l (B l) (C l) (hC l) (hB l)
  have hsum : Summable T := hs.of_norm_bounded ht
  refine ⟨∑' l, T l, tsum_of_norm_bounded hs.hasSum ht, ?_⟩
  intro j k x
  let E := (lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 k).comp
    (ContinuousLinearMap.apply ℂ (PhaseSeq d (PhaseGrad d m))
      (lp.single (E := fun _ : PhaseMode d => PhaseGrad d m) 2 j x))
  change E (∑' l, T l) = _
  rw [E.map_tsum hsum, tsum_eq_single (k-j)]
  · change T (k-j) (lp.single 2 j x) k = _
    rw [shiftTerm_apply, show k-(k-j) = j by abel, lp.single_apply_self]
  · intro l hl
    change T l (lp.single 2 j x) k = 0
    have hne : k-l ≠ j := by
      intro heq
      apply hl
      rw [← heq]
      abel
    have hz : lp.single (E := fun _ : PhaseMode d => PhaseGrad d m) 2 j x (k-l) = 0 :=
      lp.single_apply_ne (E := fun _ : PhaseMode d => PhaseGrad d m) 2 j x hne
    rw [shiftTerm_apply, hz, map_zero]

/-- NOTE §3. Fourier expansion as in
AKMP L421–468 and ellipticity as in SZ16 L138–145, SZ17 L157–175. -/
public theorem PhaseWeightedOperator.proof : PhaseWeightedOperator.Stmt := by
  intro d s
  let p := s.natAbs + 1
  obtain ⟨C, hC, hdec⟩ := kernel_decay d p
  refine ⟨p+d+2, ?_⟩
  intro m ell M hell hM
  let D : ℝ := (Fintype.card (Fin d × Fin m) : ℝ)^2 * (C*M)
  let F : ℝ := (s.natAbs : ℝ)*D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let eps₀ := min 1 (ell/(2*(1+F)))
  have hε₀ : 0 < eps₀ := lt_min (by norm_num) (by positivity)
  have hε₁ : eps₀ ≤ 1 := min_le_left _ _
  refine ⟨1+D+F, by positivity, eps₀, hε₀, hε₁, ?_⟩
  intro A he hA hb eps heps heps₀
  have heps₁ := heps₀.trans hε₁
  let a (l : PhaseMode d) := cellWeight l^p * ‖phaseKernel A l‖
  have ha (l : PhaseMode d) : 0 ≤ a l := by dsimp [a, cellWeight]; positivity
  obtain ⟨hs, hta⟩ := hdec m M hM A hA hb
  change Summable a at hs
  change ∑' l, a l ≤ D at hta
  have hbase (l k : PhaseMode d) : ‖phaseKernel A l‖ ≤ a l := by
    have hw : 1 ≤ cellWeight l := by unfold cellWeight; linarith [norm_nonneg (lattice l)]
    have hw' := one_le_pow₀ (n := p) hw
    dsimp [a]
    nlinarith [norm_nonneg (phaseKernel A l)]
  obtain ⟨L₀, hn₀, hr₀⟩ := sum_shift (fun l _ => phaseKernel A l) a ha hbase hs
  have hc₀ := unweighted_accretive A he hA L₀ hr₀
  let b (l : PhaseMode d) := (s.natAbs : ℝ)*eps*a l
  let B (l k : PhaseMode d) :=
    ((phaseWeight eps s k / phaseWeight eps s (k-l)-1 : ℝ) : ℂ) • phaseKernel A l
  have hb₀ (l : PhaseMode d) : 0 ≤ b l :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) heps.le) (ha l)
  have hb₁ (l k : PhaseMode d) : ‖B l k‖ ≤ b l := by
    have h := ratio_diff heps.le heps₁ s k (k-l)
    rw [show k-(k-l) = l by abel] at h
    dsimp [B, b, a]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((s.natAbs : ℝ)*eps*cellWeight l^p)*‖phaseKernel A l‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring
  have hbSum : Summable b := hs.mul_left _
  obtain ⟨L₁, hn₁, hr₁⟩ := sum_shift B b hb₀ hb₁ hbSum
  have hn₀' : ‖L₀‖ ≤ D := hn₀.trans hta
  have hn₁' : ‖L₁‖ ≤ eps*F := by
    refine hn₁.trans ?_
    change (∑' l, ((s.natAbs : ℝ)*eps)*a l) ≤ _
    rw [tsum_mul_left]
    calc
      _ ≤ ((s.natAbs : ℝ)*eps)*D := mul_le_mul_of_nonneg_left hta (by positivity)
      _ = _ := by dsimp [F]; ring
  refine ⟨L₀+L₁, ⟨?_, ?_⟩, ?_⟩
  · have hh : eps*F ≤ F := by nlinarith
    exact (norm_add_le _ _).trans (by linarith)
  · intro x
    have hsmall : eps*F ≤ ell/2 := by
      have h := heps₀.trans (min_le_right 1 (ell/(2*(1+F))))
      have hp : 0 < 2*(1+F) := by positivity
      have h' := (le_div_iff₀ hp).mp h
      nlinarith
    have h1 : (inner ℂ x (L₁ x)).re ≥ -(eps*F*‖x‖^2) := by
      have h := norm_inner_le_norm (𝕜 := ℂ) x (L₁ x)
      have hh := L₁.le_of_opNorm_le hn₁' x
      have hi : ‖inner ℂ x (L₁ x)‖ ≤ eps*F*‖x‖^2 := by
        calc
          _ ≤ ‖x‖*(eps*F*‖x‖) := h.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
          _ = _ := by ring
      have hre := Complex.abs_re_le_norm (inner ℂ x (L₁ x))
      linarith [(neg_le_abs _).trans (hre.trans hi)]
    rw [add_apply, inner_add_right, Complex.add_re]
    have hx := hc₀ x
    have hh := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x‖)
    nlinarith
  · intro j k x
    rw [add_apply, lp.coeFn_add, Pi.add_apply, hr₀, hr₁]
    dsimp [B]
    rw [show k-(k-j) = j by abel, smul_apply]
    let r := phaseWeight eps s k / phaseWeight eps s j
    let v := phaseKernel A (k-j) x
    change v + ((r-1 : ℝ) : ℂ) • v = r • v
    have hr : ((r-1 : ℝ) : ℂ) • v = (r-1) • v :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (r-1) v).symm
    rw [hr, sub_smul, one_smul]
    abel

end BoundaryLayers
