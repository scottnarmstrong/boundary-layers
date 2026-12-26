/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.JetCalculus
public import BoundaryLayers.Proofs.Found.NormalRecoveryAndHigherWeakJets.TangentialEquation
public import BoundaryLayers.Statements.Found.Shared
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Recovery of the normal derivative from the coercive block.
AKMP L962–968 and L1030–1032, SZ16 L983–1011. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology Matrix Matrix.Norms.Elementwise

noncomputable section

namespace BoundaryLayers
open NormalJets
namespace NormalJets

variable {q d m : ℕ}

private theorem block_coercive {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (x : Point d) (n : Fin d) (v : Value m) :
    ell * ‖v‖ ^ 2 ≤ inner ℝ (matrixOp (A x n n) v) v := by
  classical
  let ξ : Fin d → Fin m → ℝ := fun i α => if i = n then v α else 0
  have he := (hA.2 x ξ).1
  have hn : gradientNormSq ξ = ‖v‖ ^ 2 := by
    rw [gradientNormSq, EuclideanSpace.real_norm_sq_eq]
    simp only [ξ, ite_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hn] at he
  refine he.trans_eq ?_
  unfold energyForm
  simp only [ξ, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero]
  rw [matrixOp_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change _ = ∑ α, v α * ∑ β, A x n n α β * v β
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem block_lower {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (x : Point d) (n : Fin d) (v : Value m) :
    ell * ‖v‖ ≤ ‖matrixOp (A x n n) v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  calc
    ell * ‖v‖ * ‖v‖ = ell * ‖v‖ ^ 2 := by ring
    _ ≤ inner ℝ (matrixOp (A x n n) v) v := block_coercive hA x n v
    _ ≤ _ := real_inner_le_norm _ _

private theorem block_det {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (x : Point d) (n : Fin d) : IsUnit (A x n n).det := by
  rw [isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := block_lower hA x n (vec v)
  rw [matrixOp_apply] at h
  change ell * ‖vec v‖ ≤ ‖vec ((A x n n) *ᵥ v)‖ at h
  rw [hv0, show vec (0 : Fin m → ℝ) = 0 from rfl, norm_zero] at h
  have hz : vec v = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hA.1)
  exact hv (congrArg WithLp.ofLp hz)

private theorem inv_block_apply {A : Block m} (hA : IsUnit A.det) (v : Value m) :
    matrixOp A⁻¹ (matrixOp A v) = v := by
  rw [matrixOp_apply, matrixOp_apply]
  change vec (A⁻¹ *ᵥ (A *ᵥ fun i => v i)) = v
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  rfl

private theorem block_inv_bound {A : Coeff d m} {ell : ℝ} (hA : Elliptic ell A)
    (x : Point d) (n : Fin d) : ‖matrixOp (A x n n)⁻¹‖ ≤ ell⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hA.1.le)
  intro v
  have hi : matrixOp (A x n n) (matrixOp (A x n n)⁻¹ v) = v := by
    rw [matrixOp_apply, matrixOp_apply]
    change vec ((A x n n) *ᵥ ((A x n n)⁻¹ *ᵥ fun i => v i)) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (block_det hA x n), Matrix.one_mulVec]
    rfl
  have h := block_lower hA x n (matrixOp (A x n n)⁻¹ v)
  rw [hi] at h
  exact (le_inv_mul_iff₀ hA.1).mpr h

private theorem det_smooth {I : Type*} [Fintype I] [DecidableEq I]
    {K : Set (Point d)} {B : Point d → Matrix I I ℝ}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) K) :
    ContDiffOn ℝ ∞ (fun x => (B x).det) K := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hB (σ i) i)

private theorem inverse_smooth {K : Set (Point d)} {B : Point d → Block m}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) K) (hdet : ∀ x ∈ K, IsUnit (B x).det) :
    ContDiffOn ℝ ∞ (fun x => matrixOp (B x)⁻¹) K := by
  have h : ContDiffOn ℝ ∞ (fun x => (B x)⁻¹) K := by
    apply matrix_smooth
    intro i j
    have hadj : ContDiffOn ℝ ∞ (fun x => (B x).adjugate i j) K := by
      simp only [Matrix.adjugate_apply]
      apply det_smooth
      intro a b
      by_cases h : a = j
      · subst a
        simp only [Matrix.updateRow_self]
        exact contDiffOn_const
      · simpa [Matrix.updateRow_ne h] using hB a b
    have hh := ((det_smooth hB).inv (fun x hx => (hdet x hx).ne_zero)).mul hadj
    apply hh.congr
    intro x hx
    have h := congrArg (fun M : Block m => M i j) (Matrix.nonsing_inv_apply (B x) (hdet x hx))
    simpa only [Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
      IsUnit.unit_spec, Pi.inv_apply] using h
  exact (matrixOp (I := Fin m) (J := Fin m)).contDiff.comp_contDiffOn h


private theorem inverse_deriv {K : Set (Point d)} (hK : IsOpen K)
    {B D : Point d → Value m →L[ℝ] Value m}
    (hB : ContDiffOn ℝ ∞ B K) (hD : ContDiffOn ℝ ∞ D K)
    (hBD : ∀ x ∈ K, ∀ v, D x (B x v) = v) {x : Point d} (hx : x ∈ K)
    (i : Fin d) (v : Value m) :
    derivCoord i D x (B x v) = -D x (derivCoord i B x v) := by
  have hDx := (hD.contDiffAt (hK.mem_nhds hx)).differentiableAt (by simp)
  have hBx := (hB.contDiffAt (hK.mem_nhds hx)).differentiableAt (by simp)
  have h := hDx.hasFDerivAt.clm_apply (hBx.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have heq : (fun y => D y (B y v)) =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [hK.mem_nhds hx] with y hy
    exact hBD y hy v
  have hz := congrArg (fun L : Point d →L[ℝ] Value m => L (basis i))
    ((h.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_const v x))
  change D x (B x (0 : Value m) + derivCoord i B x v) +
    derivCoord i D x (B x v) = 0 at hz
  rw [map_zero, zero_add, add_eq_zero_iff_eq_neg] at hz
  exact neg_eq_iff_eq_neg.mp hz.symm


private theorem exponent_two : exponent 2 = 2 := by norm_num [exponent]

private theorem norm_nonnegative {E : Type*} [NormedAddCommGroup E] {μ : Measure (Point d)}
    (u : Point d → E) : 0 ≤ normLp 2 μ u := lpNorm_nonneg

private theorem bounded_operator {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set (Point d)} (hK : MeasurableSet K)
    {B : Point d → E →L[ℝ] F} (hB : ContinuousOn B K) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x ∈ K, ‖B x‖ ≤ L) {v : Point d → E} (hv : MemLp v 2 (volume.restrict K)) :
    LpBound 2 (volume.restrict K) (fun x => B x (v x)) (L * normLp 2 (volume.restrict K) v) := by
  have h := operator_memLp hK hB hb hv
  refine ⟨by simpa only [exponent_two] using h, ?_⟩
  let μ := volume.restrict K
  have he : ∀ᵐ x ∂μ, ‖B x (v x)‖ ≤ (L • (fun x => ‖v x‖)) x := by
    filter_upwards [ae_restrict_mem hK] with x hx
    exact (B x).le_of_opNorm_le (hb x hx) _
  have hdom := hv.norm.const_smul L
  have he' := eLpNorm_mono_ae_real h.aestronglyMeasurable he (p := 2)
  have hle := ENNReal.toReal_mono hdom.eLpNorm_ne_top he'
  simpa only [normLp, exponent_two, toReal_eLpNorm, lpNorm_const_smul,
    coe_nnnorm, Real.norm_of_nonneg hL, lpNorm_norm hv.aestronglyMeasurable] using hle

private theorem norm_row {μ : Measure (Point d)} {V : FluxField d m} (hV : MemLp V 2 μ)
    (i : Fin d) : normLp 2 μ (fluxRow V i) ≤ normLp 2 μ V := by
  simp only [normLp, exponent_two, ← lpNorm_norm hV.aestronglyMeasurable (p := 2)]
  exact lpNorm_mono_real hV.norm (fun x => rowMap_norm i (V x))

private theorem bound_add {μ : Measure (Point d)} {u v : Field d m} {a b : ℝ}
    (hu : LpBound 2 μ u a) (hv : LpBound 2 μ v b) : LpBound 2 μ (u + v) (a + b) :=
  ⟨hu.1.add hv.1, (lpNorm_add_le hu.1 (g := v) (by norm_num [exponent])).trans
    (add_le_add hu.2 hv.2)⟩

private theorem bound_sub {μ : Measure (Point d)} {u v : Field d m} {a b : ℝ}
    (hu : LpBound 2 μ u a) (hv : LpBound 2 μ v b) : LpBound 2 μ (u - v) (a + b) :=
  ⟨hu.1.sub hv.1, (lpNorm_sub_le hu.1 (g := v) (by norm_num [exponent])).trans
    (add_le_add hu.2 hv.2)⟩

private theorem bound_sum {I : Type*} {μ : Measure (Point d)} (s : Finset I)
    {u : I → Field d m} {L : ℝ} (hu : ∀ i ∈ s, LpBound 2 μ (u i) L) :
    LpBound 2 μ (∑ i ∈ s, u i) (s.card * L) := by
  have hu' : ∀ i ∈ s, MemLp (u i) (exponent 2) μ := fun i hi => (hu i hi).1
  refine ⟨?_, (lpNorm_sum_le hu' (by norm_num [exponent])).trans ?_⟩
  · rw [show (∑ i ∈ s, u i) = (fun x => ∑ i ∈ s, u i x) by funext x; rw [Finset.sum_apply]]
    exact memLp_finsetSum s hu'
  · exact (Finset.sum_le_sum fun i hi => (hu i hi).2).trans_eq (by simp)

private theorem weak_sum {I : Type*} {K : Set (Point d)} {a : Fin d}
    (s : Finset I) {u g : I → Field d m}
    (hu : ∀ i ∈ s, MemLp (u i) 2 (volume.restrict K))
    (hg : ∀ i ∈ s, MemLp (g i) 2 (volume.restrict K))
    (h : ∀ i ∈ s, Weak K a (u i) (g i)) : Weak K a (∑ i ∈ s, u i) (∑ i ∈ s, g i) := by
  intro v hv
  simp only [Finset.sum_apply, sum_inner]
  rw [integral_finsetSum _ (fun i hi => pairing_integrable (hu i hi) ((hv.deriv a).memLp _)),
    integral_finsetSum _ (fun i hi => pairing_integrable (hg i hi) (hv.memLp _)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi v hv

private theorem normal_solve {K : Set (Point d)} (hK : IsOpen K)
    {B D : Point d → Value m →L[ℝ] Value m}
    (hB : ContDiffOn ℝ ∞ B K) (hD : ContDiffOn ℝ ∞ D K)
    (hBD : ∀ x ∈ K, ∀ v, D x (B x v) = v) {i : Fin d} {u r : Field d m}
    (hw : Weak K i (fun x => B x (u x)) (fun x => r x + derivCoord i B x (u x)))
    (hu : MemLp u 2 (volume.restrict K))
    (hr : MemLp (fun x => D x (r x)) 2 (volume.restrict K))
    (hb : MemLp (fun x => D x (derivCoord i B x (u x))) 2 (volume.restrict K)) :
    Weak K i u (fun x => D x (r x)) := by
  intro v hv
  have h := hw _ (operator_test hK hD hv)
  have hl : (fun x => inner ℝ (B x (u x)) (derivCoord i (fun y => (D y).adjoint (v y)) x)) =ᵐ[volume.restrict K]
      (fun x => inner ℝ (u x) (derivCoord i v x) -
        inner ℝ (D x (derivCoord i B x (u x))) (v x)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [operator_test_deriv ((hD.contDiffAt (hK.mem_nhds hx)).differentiableAt (by simp))
      (hv.1.differentiable (by simp) x), inner_add_right]
    simp only [ContinuousLinearMap.adjoint_inner_right]
    rw [hBD x hx, inverse_deriv hK hB hD hBD hx, inner_neg_left, sub_eq_add_neg]
  rw [integral_congr_ae hl] at h
  simp only [ContinuousLinearMap.adjoint_inner_right, map_add, inner_add_left] at h
  rw [integral_sub (pairing_integrable hu ((hv.deriv i).memLp _)) (pairing_integrable hb (hv.memLp _)),
    integral_add (pairing_integrable hr (hv.memLp _)) (pairing_integrable hb (hv.memLp _))] at h
  linarith only [h]


private theorem block_deriv {K : Set (Point d)} (hK : IsOpen K) {A : Coeff d m}
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) K)
    (i j a : Fin d) {x : Point d} (hx : x ∈ K) :
    derivCoord a (fun y => matrixOp (A y i j)) x = matrixOp (coeffPartial A a x i j) := by
  have he (α β : Fin m) := ((hA i j α β).contDiffAt (hK.mem_nhds hx)).differentiableAt
    (by simp)
  have hd := ((matrix_smooth (hA i j)).contDiffAt (hK.mem_nhds hx)).differentiableAt (by simp)
  have hh := (matrixOp (I := Fin m) (J := Fin m)).hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ (matrixOp ∘ fun y => A y i j) x (basis a) = _
  rw [hh.fderiv]
  change matrixOp (derivCoord a (fun y => A y i j) x) = _
  congr 1
  ext α β
  exact matrix_deriv he a α β

private def offDiagonal (n i : Fin d) : Finset (Fin d) :=
  if i = n then Finset.univ.erase n else Finset.univ

private theorem off_pair {n i j : Fin d} (hj : j ∈ offDiagonal n i) :
    i ≠ n ∨ j ≠ n := by
  by_cases h : i = n
  · right
    simpa [offDiagonal, h] using hj
  · exact Or.inl h

private theorem coefficient_row_split (A : Coeff d m) (W : FluxField d m)
    (i n : Fin d) :
    fluxRow (actOnGradient A W) i =
      (if i = n then (fun x => matrixOp (A x n n) (fluxRow W n x)) else 0) +
      ∑ j ∈ offDiagonal n i, fun x => matrixOp (A x i j) (fluxRow W j x) := by
  classical
  funext x
  ext α
  simp only [Pi.add_apply, Finset.sum_apply, PiLp.add_apply]
  have hsum : (∑ j ∈ offDiagonal n i, matrixOp (A x i j) (fluxRow W j x)) α =
      ∑ j ∈ offDiagonal n i, ∑ β, A x i j α β * W x (j, β) := by
    change (EuclideanSpace.proj (𝕜 := ℝ) α) (∑ j ∈ offDiagonal n i,
      matrixOp (A x i j) (fluxRow W j x)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [matrixOp_apply]
    rfl
  rw [hsum]
  change ∑ j, ∑ β, A x i j α β * W x (j, β) = _ + _
  by_cases hi : i = n
  · subst i
    simp only [offDiagonal, ite_true, matrixOp_apply]
    exact (Finset.add_sum_erase _ (fun j => ∑ β, A x n j α β * W x (j, β))
      (Finset.mem_univ n)).symm
  · simp [offDiagonal, hi]


private theorem diagonal_distribution {K : Set (Point d)}
    {A : Coeff d m} {f : Field d m} {G W : FluxField d m}
    {n : Fin d} {B : Point d → Value m →L[ℝ] Value m} {P Q L : Fin d → Field d m}
    (he : ∀ v, Test K v →
      (∫ x in K, gradientPair A W (gradVec v) x) = volumeLoad K f G v)
    (hf : MemLp f 2 (volume.restrict K)) (hG : MemLp G 2 (volume.restrict K))
    (hB : MemLp (fun x => B x (fluxRow W n x)) 2 (volume.restrict K))
    (hP : ∀ i, MemLp (P i) 2 (volume.restrict K))
    (hQ : ∀ i, MemLp (Q i) 2 (volume.restrict K))
    (hL : ∀ i, MemLp (L i) 2 (volume.restrict K))
    (hr : ∀ i, fluxRow (actOnGradient A W) i =
      (if i = n then (fun x => B x (fluxRow W n x)) else 0) + P i)
    (hPQ : ∀ i, Weak K i (P i) (Q i)) (hGL : ∀ i, Weak K i (fluxRow G i) (L i)) :
    Weak K n (fun x => B x (fluxRow W n x)) ((∑ i, L i) - f - ∑ i, Q i) := by
  classical
  intro v hv
  let μ := volume.restrict K
  let b : Field d m := fun x => B x (fluxRow W n x)
  have hm (i : Fin d) : MemLp (if i = n then b else 0) 2 μ := by
    by_cases hi : i = n
    · simpa only [hi, ite_true, b] using hB
    · simp [hi]
  have hAW : MemLp (actOnGradient A W) 2 μ := by
    have hh := (stack_memLp (fun i => (hm i).add (hP i))).1
    apply MemLp.ae_eq _ hh
    apply Eventually.of_forall
    intro x
    ext ⟨i, α⟩
    exact congrArg (fun g : Field d m => g x α) (hr i).symm
  have hgrad := grad_memLp hv μ
  have h := he v hv
  unfold gradientPair volumeLoad at h
  rw [row_pair_integral hAW hgrad, row_pair_integral hG hgrad] at h
  simp only [grad_row] at h
  have hs (i : Fin d) :
      (∫ x, inner ℝ (fluxRow (actOnGradient A W) i x) (derivCoord i v x) ∂μ) =
        (if i = n then (∫ x, inner ℝ (b x) (derivCoord n v x) ∂μ) else 0) -
        (∫ x, inner ℝ (Q i x) (v x) ∂μ) := by
    rw [hr i]
    simp only [Pi.add_apply, inner_add_left]
    rw [integral_add (pairing_integrable (hm i) ((hv.deriv i).memLp μ))
      (pairing_integrable (hP i) ((hv.deriv i).memLp μ)), hPQ i v hv, sub_eq_add_neg]
    by_cases hi : i = n <;> simp [hi, b, μ]
  simp_rw [hs, fun i => hGL i v hv] at h
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ n),
    Finset.sum_neg_distrib] at h
  have hL' : MemLp (∑ i, L i) 2 μ := by
    rw [show (∑ i, L i) = (fun x => ∑ i, L i x) by funext x; rw [Finset.sum_apply]]
    exact memLp_finsetSum _ (fun i _ => hL i)
  have hvp := hv.memLp μ
  have hQ' : MemLp (∑ i, Q i) 2 μ := by
    rw [show (∑ i, Q i) = (fun x => ∑ i, Q i x) by funext x; rw [Finset.sum_apply]]
    exact memLp_finsetSum _ (fun i _ => hQ i)
  have h₁ := pairing_integrable hL' hvp
  have h₂ := pairing_integrable hf hvp
  have h₃ := pairing_integrable hQ' hvp
  change (∫ x, inner ℝ (b x) (derivCoord n v x) ∂μ) =
    -(∫ x, inner ℝ (((∑ i, L i) - f - ∑ i, Q i) x) (v x) ∂μ)
  simp only [Pi.sub_apply, inner_sub_left]
  rw [integral_sub (f := fun x => inner ℝ ((∑ i, L i) x) (v x) - inner ℝ (f x) (v x))
    (h₁.sub h₂) h₃, integral_sub h₁ h₂]
  simp only [Finset.sum_apply, sum_inner]
  rw [integral_finsetSum _ (fun i _ => pairing_integrable (hL i) hvp),
    integral_finsetSum _ (fun i _ => pairing_integrable (hQ i) hvp)]
  change _ = (∫ x, inner ℝ (f x) (v x) ∂μ) +
    -∑ i, ∫ x, inner ℝ (L i x) (v x) ∂μ at h
  linarith only [h]


/-- The specified constant and the solved weak identity use the same normal block. -/
private theorem normal_with_identity {q m : ℕ} (R ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
      (G W : FluxField (q + 1) m) (DG V : Fin (q + 1) → FluxField (q + 1) m),
      let n := Fin.last q
      let D := flatRegion q false
      let K := D ∩ Metric.ball 0 R
      let μ := volume.restrict K
      let X := fun i j => if j = n then fluxRow (V i) n else fluxRow (V j) i
      let rhs : Field (q + 1) m := fun x =>
        (∑ i, fluxRow (DG i) i x) - f x -
          (∑ i, ∑ j, matrixOp (coeffPartial A i x i j) (fluxRow W j x)) -
          (∑ i, ∑ j ∈ offDiagonal n i, matrixOp (A x i j) (X i j x))
      Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound 1 1 K M A → MemLp f 2 μ →
      (∀ i, HasWeakGradientOn K (fluxRow G i) (DG i)) →
      HasWeakGradientOn K u W →
      (∀ v, Test K v →
        (∫ x in K, gradientPair A W (gradVec v) x) = volumeLoad K f G v) →
      (∀ i, i ≠ n → HasWeakGradientOn K (fluxRow W i) (V i)) →
      ∃ Z : FluxField (q + 1) m, HasWeakGradientOn K (fluxRow W n) Z ∧
        normLp 2 μ Z ≤ C * (normLp 2 μ f + normLp 2 μ W +
          ∑ i, normLp 2 μ (DG i) + ∑ i ∈ Finset.univ.erase n, normLp 2 μ (V i)) ∧
        fluxRow Z n =ᵐ[μ] fun x => matrixOp (A x n n)⁻¹ (rhs x) := by
  classical
  let c := (matrixOp (I := Fin m) (J := Fin m)).opNorm * M
  let s : ℝ := q + 1
  let b := s + 1 + s * (s * (c + c)) + c
  have hc : 0 ≤ c := mul_nonneg (matrixOp (I := Fin m) (J := Fin m)).opNorm_nonneg hM
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨s * (1 + ell⁻¹ * b), by positivity, ?_⟩
  intro A f u G W DG V n D K μ X rhs hEll hSmooth hAB hf hDG hWg he hV
  let T := normLp 2 μ f + normLp 2 μ W +
    ∑ i, normLp 2 μ (DG i) + ∑ i ∈ Finset.univ.erase n, normLp 2 μ (V i)
  have hDGnon : 0 ≤ ∑ i, normLp 2 μ (DG i) := Finset.sum_nonneg fun i _ => norm_nonnegative (DG i)
  have hVnon : 0 ≤ ∑ i ∈ Finset.univ.erase n, normLp 2 μ (V i) :=
    Finset.sum_nonneg fun i _ => norm_nonnegative (V i)
  have hfT : normLp 2 μ f ≤ T := by
    dsimp [T]
    linarith only [hDGnon, hVnon, norm_nonnegative (μ := μ) W]
  have hWT : normLp 2 μ W ≤ T := by
    dsimp [T]
    have h₁ := norm_nonnegative (μ := μ) f
    have h₂ := Finset.sum_nonneg (s := Finset.univ)
      (f := fun i => normLp 2 μ (DG i)) fun i _ => norm_nonnegative (DG i)
    have h₃ := Finset.sum_nonneg (s := Finset.univ.erase n)
      (f := fun i => normLp 2 μ (V i)) fun i _ => norm_nonnegative (V i)
    linarith
  have hT : 0 ≤ T := (norm_nonnegative f).trans hfT
  have hDGT (i : Fin (q + 1)) : normLp 2 μ (DG i) ≤ T := by
    dsimp [T]
    have h₁ := Finset.single_le_sum
      (f := fun i => normLp 2 μ (DG i)) (fun j _ => norm_nonnegative (DG j)) (Finset.mem_univ i)
    have h₂ := Finset.sum_nonneg (s := Finset.univ.erase n)
      (f := fun i => normLp 2 μ (V i)) fun i _ => norm_nonnegative (V i)
    linarith only [h₁, h₂, norm_nonnegative (μ := μ) f, norm_nonnegative (μ := μ) W]
  have hVT (i : Fin (q + 1)) (hi : i ≠ n) : normLp 2 μ (V i) ≤ T := by
    dsimp [T]
    have h₁ := Finset.single_le_sum (f := fun j => normLp 2 μ (V j))
      (fun j _ => norm_nonnegative (V j)) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have h₂ := Finset.sum_nonneg (s := Finset.univ)
      (f := fun i => normLp 2 μ (DG i)) fun i _ => norm_nonnegative (DG i)
    linarith only [h₁, h₂, norm_nonnegative (μ := μ) f, norm_nonnegative (μ := μ) W]
  have hK : IsOpen K := (flat_open false).inter Metric.isOpen_ball
  have hS (i j : Fin (q + 1)) (α β : Fin m) : ContDiffOn ℝ ∞ (fun x => A x i j α β) K := by
    obtain ⟨U, _, hu, hs⟩ := hSmooth i j α β
    exact hs.mono ((inter_subset_inter_left _ subset_closure).trans hu)
  let B := fun i j (x : Point (q + 1)) => matrixOp (A x i j)
  let B' := fun i j (x : Point (q + 1)) => matrixOp (coeffPartial A i x i j)
  have hB (i j : Fin (q + 1)) : ContDiffOn ℝ ∞ (B i j) K :=
    (matrixOp (I := Fin m) (J := Fin m)).contDiff.comp_contDiffOn (matrix_smooth (hS i j))
  have hB'd (i j : Fin (q + 1)) {x : Point (q + 1)} (hx : x ∈ K) :
      derivCoord i (B i j) x = B' i j x := block_deriv hK hS i j i hx
  have hB' (i j : Fin (q + 1)) : ContDiffOn ℝ ∞ (B' i j) K := by
    have hder : ContDiffOn ℝ ∞ (derivCoord i (B i j)) K :=
      ((hB i j).fderiv_of_isOpen hK (m := ∞) (by simp)).clm_apply contDiffOn_const
    exact hder.congr (fun _ hx => (hB'd i j hx).symm)
  have hBc (i j : Fin (q + 1)) {x : Point (q + 1)} (hx : x ∈ K) : ‖B i j x‖ ≤ c :=
    matrix_norm hM fun α β => (entry_bound hAB hx i j α β).1
  have hB'c (i j : Fin (q + 1)) {x : Point (q + 1)} (hx : x ∈ K) : ‖B' i j x‖ ≤ c :=
    matrix_norm hM fun α β => (entry_bound hAB hx i j α β).2 i
  let L := fun i => fluxRow (DG i) i
  have hL (i : Fin (q + 1)) : LpBound 2 μ (L i) T := by
    have hi := (hDG i).2.1
    exact ⟨by simpa only [exponent_two] using row_memLp hi i, (norm_row hi i).trans (hDGT i)⟩
  have hW (j : Fin (q + 1)) := row_memLp hWg.2.1 j
  have hX (i j : Fin (q + 1)) (hj : j ∈ offDiagonal n i) :
      LpBound 2 μ (X i j) T ∧ Weak K i (fluxRow W j) (X i j) := by
    by_cases hjn : j = n
    · subst j
      have hi := (off_pair hj).resolve_right (fun h => h rfl)
      rw [show X i n = fluxRow (V i) n by simp [X]]
      have hi' := (hV i hi).2.1
      refine ⟨⟨by simpa only [exponent_two] using row_memLp hi' n,
        (norm_row hi' n).trans (hVT i hi)⟩, ?_⟩
      exact (weak_coord hWg i).comm (weak_coord hWg n) (weak_coord (hV i hi) n)
    · rw [show X i j = fluxRow (V j) i by simp [X, hjn]]
      have hj' := (hV j hjn).2.1
      exact ⟨⟨by simpa only [exponent_two] using row_memLp hj' i,
        (norm_row hj' i).trans (hVT j hjn)⟩, weak_coord (hV j hjn) i⟩
  let Pij : Fin (q + 1) → Fin (q + 1) → Field (q + 1) m :=
    fun i j x => B i j x (fluxRow W j x)
  let Qij : Fin (q + 1) → Fin (q + 1) → Field (q + 1) m :=
    fun i j x => B i j x (X i j x)
  let Eij : Fin (q + 1) → Fin (q + 1) → Field (q + 1) m :=
    fun i j x => B' i j x (fluxRow W j x)
  have hPij (i j : Fin (q + 1)) : MemLp (Pij i j) 2 μ :=
    operator_memLp hK.measurableSet (hB i j).continuousOn (fun _ => hBc i j) (hW j)
  have hQij (i j : Fin (q + 1)) (hj : j ∈ offDiagonal n i) :
      LpBound 2 μ (Qij i j) (c * T) := by
    have hp := bounded_operator hK.measurableSet (hB i j).continuousOn hc (fun _ => hBc i j)
      (by simpa only [exponent_two] using (hX i j hj).1.1)
    exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left (hX i j hj).1.2 hc)⟩
  have hEij (i j : Fin (q + 1)) : LpBound 2 μ (Eij i j) (c * T) := by
    have hp := bounded_operator hK.measurableSet (hB' i j).continuousOn hc
      (fun _ => hB'c i j) (hW j)
    exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left
      ((norm_row hWg.2.1 j).trans hWT) hc)⟩
  let P := fun i => ∑ j ∈ offDiagonal n i, Pij i j
  let Q := fun i => ∑ j ∈ offDiagonal n i, (Qij i j + Eij i j)
  have hQij' (i j : Fin (q + 1)) (hj : j ∈ offDiagonal n i) :
      LpBound 2 μ (Qij i j + Eij i j) ((c + c) * T) := by
    rw [add_mul]
    exact bound_add (hQij i j hj) (hEij i j)
  have hP (i : Fin (q + 1)) : MemLp (P i) 2 μ := by
    dsimp only [P]
    rw [show (∑ j ∈ offDiagonal n i, Pij i j) =
      (fun x => ∑ j ∈ offDiagonal n i, Pij i j x) by funext x; rw [Finset.sum_apply]]
    exact memLp_finsetSum _ (fun j _ => hPij i j)
  have hQ (i : Fin (q + 1)) : LpBound 2 μ (Q i) (s * (c + c) * T) := by
    have hh := bound_sum (offDiagonal n i) (hQij' i)
    refine ⟨hh.1, hh.2.trans ?_⟩
    rw [mul_assoc s]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (add_nonneg hc hc) hT)
    have hh' := Finset.card_le_univ (offDiagonal n i)
    rw [Fintype.card_fin] at hh'
    simpa only [s, Nat.cast_add, Nat.cast_one] using
      (show ((offDiagonal n i).card : ℝ) ≤ ((q + 1 : ℕ) : ℝ) by exact_mod_cast hh')
  have hPQ (i : Fin (q + 1)) : Weak K i (P i) (Q i) := by
    apply weak_sum (offDiagonal n i) (fun j _ => hPij i j)
      (fun j hj => by simpa only [exponent_two] using (hQij' i j hj).1)
    intro j hj
    have hh : MemLp (fun x => derivCoord i (B i j) x (fluxRow W j x)) 2 μ := by
      apply MemLp.ae_eq _ (by simpa only [exponent_two] using (hEij i j).1)
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [hB'd i j hx]
    apply ((hX i j hj).2.operate hK (hB i j) (hPij i j)
      (by simpa only [exponent_two] using (hQij i j hj).1) hh).congr EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    change B i j x (X i j x) + derivCoord i (B i j) x (fluxRow W j x) =
      B i j x (X i j x) + B' i j x (fluxRow W j x)
    rw [hB'd i j hx]
  have hG : MemLp G 2 μ := by
    apply MemLp.ae_eq _ (stack_memLp (fun i => (hDG i).1)).1
    exact .of_forall fun x => by ext ⟨i, α⟩; rfl
  let r : Field (q + 1) m := (∑ i, L i) - f - ∑ i, Q i
  have hr : Weak K n (Pij n n) r := diagonal_distribution he hf hG (hPij n n)
    hP (fun i => by simpa only [exponent_two] using (hQ i).1)
    (fun i => by simpa only [exponent_two] using (hL i).1)
    (fun i => coefficient_row_split A W i n) hPQ (fun i => weak_coord (hDG i) i)
  let I : Point (q + 1) → Value m →L[ℝ] Value m := fun x => matrixOp (A x n n)⁻¹
  have hI : ContDiffOn ℝ ∞ I K := inverse_smooth (hS n n) (fun x _ => block_det hEll x n)
  have hIc (x : Point (q + 1)) (_ : x ∈ K) : ‖I x‖ ≤ ell⁻¹ := block_inv_bound hEll x n
  have hRhs : r - Eij n n = rhs := by
    funext x
    simp only [r, L, Q, Eij, Qij, rhs, Pi.sub_apply, Finset.sum_apply, Pi.add_apply,
      Finset.sum_add_distrib, B', B]
    have heq (i : Fin (q + 1)) :
        (∑ j ∈ offDiagonal n i, matrixOp (coeffPartial A i x i j) (fluxRow W j x)) +
          (if i = n then matrixOp (coeffPartial A n x n n) (fluxRow W n x) else 0) =
        ∑ j, matrixOp (coeffPartial A i x i j) (fluxRow W j x) := by
      by_cases hi : i = n
      · subst i
        simpa only [offDiagonal, ite_true, add_comm] using Finset.add_sum_erase
          (s := Finset.univ) (fun j => matrixOp (coeffPartial A n x n j) (fluxRow W j x))
          (Finset.mem_univ n)
      · simp [offDiagonal, hi]
    rw [← Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ n)]
    abel
  have hrhsB : LpBound 2 μ rhs (b * T) := by
    rw [← hRhs, show b * T = ((s * T + T) + s * (s * (c + c) * T)) + c * T by dsimp [b]; ring]
    apply bound_sub _ (hEij n n)
    apply bound_sub
    · apply bound_sub
      · simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, s]
          using bound_sum Finset.univ (fun i _ => hL i)
      · exact ⟨by simpa only [exponent_two] using hf, hfT⟩
    · simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, s]
        using bound_sum Finset.univ (fun i _ => hQ i)
  let z : Field (q + 1) m := fun x => I x (rhs x)
  have hz : LpBound 2 μ z (ell⁻¹ * b * T) := by
    rw [mul_assoc]
    have hh := bounded_operator hK.measurableSet hI.continuousOn (inv_nonneg.mpr hell.le) hIc
      (by simpa only [exponent_two] using hrhsB.1)
    exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_left hrhsB.2 (inv_nonneg.mpr hell.le))⟩
  have hE : MemLp (fun x => I x (derivCoord n (B n n) x (fluxRow W n x))) 2 μ := by
    have hh := operator_memLp hK.measurableSet hI.continuousOn hIc
      (by simpa only [exponent_two] using (hEij n n).1)
    apply MemLp.ae_eq _ hh
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    change I x (B' n n x (fluxRow W n x)) = _
    rw [hB'd n n hx]
  have hwn : Weak K n (fluxRow W n) z := by
    apply normal_solve hK (hB n n) hI (fun x _ => inv_block_apply (block_det hEll x n))
      _ (hW n) (by simpa only [exponent_two] using hz.1) hE
    apply hr.congr EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    change r x = rhs x + derivCoord n (B n n) x (fluxRow W n x)
    rw [hB'd n n hx, ← hRhs]
    change r x = r x - B' n n x (fluxRow W n x) + B' n n x (fluxRow W n x)
    abel
  let U := fun i => if i = n then z else fluxRow (V i) n
  have hU (i : Fin (q + 1)) : LpBound 2 μ (U i) ((1 + ell⁻¹ * b) * T) := by
    by_cases hi : i = n
    · simp only [U, hi, ite_true]
      refine ⟨hz.1, hz.2.trans ?_⟩
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_left hT
    · simp only [U, hi, ite_false]
      refine ⟨by simpa only [exponent_two] using row_memLp (hV i hi).2.1 n, ?_⟩
      exact ((norm_row (hV i hi).2.1 n).trans (hVT i hi)).trans (by
        rw [add_mul, one_mul]
        exact le_add_of_nonneg_right (by positivity))
  have hZ := stack_memLp fun i => by simpa only [exponent_two] using (hU i).1
  refine ⟨stack U, weak_gradient (hW n) hZ.1 (fun i => ?_), ?_, ?_⟩
  · rw [row_stack]
    by_cases hi : i = n
    · simpa [U, hi] using hwn
    · simpa [U, hi] using (weak_coord hWg i).comm (weak_coord hWg n)
        (weak_coord (hV i hi) n)
  · apply hZ.2.trans
    calc
      _ ≤ ∑ _ : Fin (q + 1), (1 + ell⁻¹ * b) * T := Finset.sum_le_sum fun i _ => (hU i).2
      _ = _ := by
        change (∑ _ : Fin (q + 1), (1 + ell⁻¹ * b) * T) = s * (1 + ell⁻¹ * b) * T
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, s, mul_assoc]
  · simp [U, z, I]

public theorem normal_interior {q m : ℕ} (R ell M : ℝ) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (A : Coeff (q + 1) m) (f u : Field (q + 1) m)
      (G W : FluxField (q + 1) m) (DG V : Fin (q + 1) → FluxField (q + 1) m),
      let n := Fin.last q
      let D := flatRegion q false
      let K := D ∩ Metric.ball 0 R
      let μ := volume.restrict K
      Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound 1 1 K M A → MemLp f 2 μ →
      (∀ i, HasWeakGradientOn K (fluxRow G i) (DG i)) →
      HasWeakGradientOn K u W →
      (∀ v, Test K v →
        (∫ x in K, gradientPair A W (gradVec v) x) = volumeLoad K f G v) →
      (∀ i, i ≠ n → HasWeakGradientOn K (fluxRow W i) (V i)) →
      ∃ Z : FluxField (q + 1) m, HasWeakGradientOn K (fluxRow W n) Z ∧
        normLp 2 μ Z ≤ C * (normLp 2 μ f + normLp 2 μ W +
          ∑ i, normLp 2 μ (DG i) + ∑ i ∈ Finset.univ.erase n, normLp 2 μ (V i)) := by
  obtain ⟨C, hC, h⟩ := normal_with_identity (q := q) (m := m) R ell M hell hM
  refine ⟨C, hC, ?_⟩
  intro A f u G W DG V n D K μ he hs hb hf hDG hW heq hV
  obtain ⟨Z, hZ, hbound, _⟩ := h A f u G W DG V he hs hb hf hDG hW heq hV
  exact ⟨Z, hZ, hbound⟩

end NormalJets

public theorem FlatNormalRecovery.proof : FlatNormalRecovery.Stmt := by
  intro q m R ell M _ hell hM
  obtain ⟨C, hC, h⟩ := NormalJets.normal_with_identity (q := q) (m := m) R ell M hell hM
  refine ⟨C, hC, ?_⟩
  intro bc A f u G W DG V D K μ hEll hSmooth hAB hf hDG he hV
  have heq (v : Field (q + 1) m) (hv : Test K v) :
      (∫ x in K, gradientPair A W (gradVec v) x) = volumeLoad K f G v :=
    (he.2.2 v ⟨hv.1, hv.2.1, fun _ => hv.2.2.trans inter_subset_left⟩
      (hv.2.2.trans inter_subset_right)).2.2.2
  obtain ⟨Z, hw, hZ, _⟩ := h A f u G W DG V hEll hSmooth hAB hf hDG he.1 heq hV
  exact ⟨Z, hw, hZ⟩


namespace NormalJets

public theorem flat_hessian (hTan : FlatTangentialDerivative.Stmt)
    {q m : ℕ} (flat : Bool) (R r ell M : ℝ) (hr : 0 < r)
    (hrR : r < R) (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (bc : BoundaryCondition) (A : Coeff (q + 1) m)
      (f u : Field (q + 1) m) (G W : FluxField (q + 1) m)
      (DG : Fin (q + 1) → FluxField (q + 1) m),
      let D := flatRegion q flat
      let K := D ∩ Metric.ball 0 R
      let K' := D ∩ Metric.ball 0 r
      let μ := volume.restrict K
      Elliptic ell A → SmoothCoeffNear (closure D ∩ Metric.ball 0 R) A →
      ScaledCoeffBound 1 1 K M A → MemLp f 2 μ →
      (∀ i, HasWeakGradientOn K (fluxRow G i) (DG i)) →
      PatchWeakEquation bc D 0 R A f G u W →
      ∃ V : Fin (q + 1) → FluxField (q + 1) m,
        (∀ a, HasWeakGradientOn K' (fluxRow W a) (V a)) ∧
        (∀ a, FlatShift q flat a → bc = .dirichlet →
          HasWeakGradientOn (Metric.ball 0 r) (D.indicator (fluxRow W a)) (D.indicator (V a))) ∧
        ∀ a, normLp 2 (volume.restrict K') (V a) ≤ C *
          (normLp 2 μ f + normLp 2 μ G + normLp 2 μ W + ∑ i, normLp 2 μ (DG i)) := by
  obtain ⟨Ct, hCt, ht⟩ := hTan (q := q) (m := m) flat R r ell M hr hrR hell hM
  obtain ⟨Cn, hCn, hn⟩ := normal_with_identity (q := q) (m := m) r ell M hell hM
  let C := Ct + Cn * (1 + (q + 1 : ℝ) * Ct)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro bc A f u G W DG D K K' μ hEll hSmooth hAB hf hDG he
  let T := normLp 2 μ f + normLp 2 μ G + normLp 2 μ W + ∑ i, normLp 2 μ (DG i)
  have hT : 0 ≤ T := add_nonneg
    (add_nonneg (add_nonneg (norm_nonnegative f) (norm_nonnegative G)) (norm_nonnegative W))
    (Finset.sum_nonneg fun i _ => norm_nonnegative (DG i))
  have hG : MemLp G 2 μ := by
    apply MemLp.ae_eq _ (stack_memLp (fun i => (hDG i).1)).1
    exact .of_forall fun x => by ext ⟨i, α⟩; rfl
  classical
  let L := fun a => if h : FlatShift q flat a then
    (ht bc A f u G W DG hEll hSmooth hAB hf hG hDG he a h).choose else 0
  have hL (a : Fin (q + 1)) (ha : FlatShift q flat a) :
      HasWeakGradientOn K' (fluxRow W a) (L a) ∧
      (bc = .dirichlet → HasWeakGradientOn (Metric.ball 0 r)
        (D.indicator (fluxRow W a)) (D.indicator (L a))) ∧
      normLp 2 (volume.restrict K') (L a) ≤ Ct * T := by
    simpa only [L, dite_eq_left ha] using
      (ht bc A f u G W DG hEll hSmooth hAB hf hG hDG he a ha).choose_spec
  have htC : Ct * T ≤ C * T := by
    apply mul_le_mul_of_nonneg_right _ hT
    exact le_add_of_nonneg_right (by positivity)
  by_cases hflat : flat = true
  · exact ⟨L, fun a => (hL a (Or.inl hflat)).1, fun a ha => (hL a ha).2.1,
      fun a => (hL a (Or.inl hflat)).2.2.trans htC⟩
  have hfalse : flat = false := Bool.eq_false_iff.mpr hflat
  subst flat
  let n := Fin.last q
  have hK : IsOpen K := (flat_open false).inter Metric.isOpen_ball
  have hsub : K' ⊆ K := inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)
  have hDG' (i : Fin (q + 1)) := weakGradient_restrict hK.measurableSet hsub (hDG i)
  have he' := restrictPatch (flat_open (q := q) false).measurableSet hrR.le he
  have hSmooth' : SmoothCoeffNear (closure D ∩ Metric.ball 0 r) A := by
    intro i j α β
    obtain ⟨U, ho, hu, hs⟩ := hSmooth i j α β
    exact ⟨U, ho, (inter_subset_inter_right _ (Metric.ball_subset_ball hrR.le)).trans hu, hs⟩
  have hAB' : ScaledCoeffBound 1 1 K' M A :=
    fun i j α β k hk x hx => hAB i j α β k hk x (hsub hx)
  have heq (v : Field (q + 1) m) (hv : Test K' v) :
      (∫ x in K', gradientPair A W (gradVec v) x) = volumeLoad K' f G v :=
    (he'.2.2 v ⟨hv.1, hv.2.1, fun _ => hv.2.2.trans inter_subset_left⟩
      (hv.2.2.trans inter_subset_right)).2.2.2
  obtain ⟨Z, hZ, hZn, _⟩ := hn A f u G W DG L hEll hSmooth' hAB'
    (hf.mono_measure (Measure.restrict_mono hsub le_rfl)) hDG' he'.1 heq
    (fun i hi => (hL i (Or.inr hi)).1)
  let V : Fin (q + 1) → FluxField (q + 1) m := fun i => if i = n then Z else L i
  refine ⟨V, fun i => ?_, fun i hi => ?_, fun i => ?_⟩
  · by_cases hi : i = n
    · subst i
      simpa only [V, ite_true] using hZ
    · simpa only [V, hi, ite_false] using (hL i (Or.inr hi)).1
  · have hni : i ≠ n := hi.resolve_left Bool.false_ne_true
    simpa only [V, hni, ite_false] using (hL i hi).2.1
  · by_cases hi : i = n
    · simp only [V, hi, ite_true]
      refine hZn.trans ?_
      have hsum : ∑ j ∈ Finset.univ.erase n, normLp 2 (volume.restrict K') (L j) ≤
          (q + 1 : ℝ) * (Ct * T) := by
        calc
          _ ≤ ∑ _ ∈ Finset.univ.erase n, Ct * T := Finset.sum_le_sum fun j hj =>
            (hL j (Or.inr (Finset.ne_of_mem_erase hj))).2.2
          _ ≤ _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hCt.le hT)
            have hcard := Finset.card_le_univ (Finset.univ.erase n)
            rw [Fintype.card_fin] at hcard
            exact_mod_cast hcard
      have hf' := normLp_restrict hsub hf
      have hW' := normLp_restrict hsub he.1.2.1
      have hDG' := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        normLp_restrict hsub (hDG j).2.1
      have hZ' : normLp 2 (volume.restrict K') f + normLp 2 (volume.restrict K') W +
          (∑ i, normLp 2 (volume.restrict K') (DG i)) +
          (∑ i ∈ Finset.univ.erase n, normLp 2 (volume.restrict K') (L i)) ≤ (1 + (q + 1 : ℝ) * Ct) * T := by
        rw [add_mul, one_mul, mul_assoc]
        dsimp [T]
        linarith only [hf', hW', hDG', hsum, norm_nonnegative (μ := μ) G]
      exact (mul_le_mul_of_nonneg_left hZ' hCn.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCt.le) hT)
    · simpa only [V, hi, ite_false] using (hL i (Or.inr hi)).2.2.trans htC

end NormalJets

end BoundaryLayers
