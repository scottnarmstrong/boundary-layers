/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Shears `y ↦ y + a(y) ν`, with `a` constant in the direction `ν`, and the transport of a divergence-form
operator by them. Expansion paper, Section 2.1 and (4.3). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.DomainElliptic

variable {d m : ℕ}

/-- A smooth function which is constant in the unit direction `ν` and has bounded derivatives. -/
structure Shear (d : ℕ) where
  ν : Point d
  unit : ‖ν‖ = 1
  a : Point d → ℝ
  smooth : ContDiff ℝ ∞ a
  along : ∀ x (t : ℝ), a (x + t • ν) = a x
  bound : ∀ n : ℕ, ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ n a x‖ ≤ K

namespace Shear

variable (S : Shear d)

/-- The map which flattens. -/
def down (x : Point d) : Point d := x - S.a x • S.ν

/-- The inverse of `down`. -/
def up (y : Point d) : Point d := y + S.a y • S.ν

theorem up_add (y : Point d) (t : ℝ) : S.up (y + t • S.ν) = S.up y + t • S.ν := by
  simp only [up, S.along]; abel

@[simp] theorem up_down (x : Point d) : S.up (S.down x) = x := by
  have h : S.a (S.down x) = S.a x := by
    have := S.along x (-S.a x)
    rwa [neg_smul, ← sub_eq_add_neg] at this
  rw [up, h, down, sub_add_cancel]

@[simp] theorem down_up (y : Point d) : S.down (S.up y) = y := by
  have h : S.a (S.up y) = S.a y := S.along y (S.a y)
  rw [down, h, up, add_sub_cancel_right]

theorem contDiff_down : ContDiff ℝ ∞ S.down := contDiff_id.sub (S.smooth.smul contDiff_const)

theorem contDiff_up : ContDiff ℝ ∞ S.up := contDiff_id.add (S.smooth.smul contDiff_const)

/-- The gradient of the shift. -/
def grad (y : Point d) : Point d := (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ S.a y)

theorem inner_grad (y v : Point d) : inner ℝ (S.grad y) v = fderiv ℝ S.a y v :=
  InnerProductSpace.toDual_symm_apply

theorem grad_apply (y : Point d) (k : Fin d) : S.grad y k = fderiv ℝ S.a y (basis k) := by
  rw [← inner_grad, basis, EuclideanSpace.inner_single_right]
  simp

theorem norm_grad (y : Point d) : ‖S.grad y‖ = ‖fderiv ℝ S.a y‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem fderiv_a_ν (y : Point d) : fderiv ℝ S.a y S.ν = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => S.a (y + t • S.ν)) (fderiv ℝ S.a y S.ν) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => y + t • S.ν) S.ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const S.ν).const_add y
    have h3 : HasFDerivAt S.a (fderiv ℝ S.a y) (y + (0 : ℝ) • S.ν) := by
      simpa using (S.smooth.differentiable (by simp) y).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  simp only [S.along] at h1
  exact h1.unique (hasDerivAt_const _ _)

theorem inner_grad_ν (y : Point d) : inner ℝ (S.grad y) S.ν = 0 := by
  rw [inner_grad, fderiv_a_ν]

theorem grad_along (y : Point d) (t : ℝ) : S.grad (y + t • S.ν) = S.grad y := by
  have h : (fun x => S.a (x + t • S.ν)) = S.a := funext fun x => S.along x t
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := S.a) (x := y) (t • S.ν)
  rw [h] at this
  rw [grad, grad, ← this]

theorem hasFDerivAt_up (y : Point d) :
    HasFDerivAt S.up (ContinuousLinearMap.id ℝ (Point d) + (fderiv ℝ S.a y).smulRight S.ν) y :=
  (hasFDerivAt_id y).add ((S.smooth.differentiable (by simp) y).hasFDerivAt.smul_const S.ν)

theorem measurePreserving_up : MeasurePreserving S.up volume volume := by
  refine ⟨S.contDiff_up.continuous.measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure (Point d)))
    (s := univ) (f := S.up)
    (f' := fun y => ContinuousLinearMap.id ℝ (Point d) + (fderiv ℝ S.a y).smulRight S.ν)
    MeasurableSet.univ.nullMeasurableSet (fun y _ => (S.hasFDerivAt_up y).hasFDerivWithinAt)
    (fun x _ y _ h => by simpa using congrArg S.down h)
  have hdet : ∀ y, (ContinuousLinearMap.id ℝ (Point d) + (fderiv ℝ S.a y).smulRight S.ν).det = 1 := by
    intro y
    have he : ((ContinuousLinearMap.id ℝ (Point d) + (fderiv ℝ S.a y).smulRight S.ν :
        Point d →L[ℝ] Point d) : Point d →ₗ[ℝ] Point d) =
        LinearMap.transvection (fderiv ℝ S.a y).toLinearMap S.ν :=
      LinearMap.ext fun v => rfl
    rw [ContinuousLinearMap.det, he, LinearMap.transvection.det]
    simp [fderiv_a_ν]
  have himage : S.up '' univ = univ :=
    image_univ_of_surjective fun x => ⟨S.down x, S.up_down x⟩
  simpa [hdet, himage] using h

theorem lpNorm_comp_up {F : Type*} [NormedAddCommGroup F] {T : Set (Point d)} (hT : MeasurableSet T)
    {u : Point d → F} (hu : MemLp u 2 (volume.restrict T)) :
    MemLp (u ∘ S.up) 2 (volume.restrict (S.up ⁻¹' T)) ∧
      lpNorm (u ∘ S.up) 2 (volume.restrict (S.up ⁻¹' T)) = lpNorm u 2 (volume.restrict T) := by
  have h := S.measurePreserving_up.restrict_preimage hT
  have h' := hu.comp_measurePreserving h
  refine ⟨h', ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving hu.aestronglyMeasurable h]

/-! ### Bounds of the derivatives -/

private theorem norm_iteratedFDeriv_id_le (i : ℕ) (hi : 1 ≤ i) (x : Point d) :
    ‖iteratedFDeriv ℝ i (id : Point d → Point d) x‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (id : Point d → Point d) = fun _ => ContinuousLinearMap.id ℝ (Point d) :=
    funext fun _ => fderiv_id
  rw [h]
  cases n with
  | zero => simpa using ContinuousLinearMap.norm_id_le
  | succ n => rw [iteratedFDeriv_const_of_ne (by omega)]; simp

private theorem norm_iteratedFDeriv_add_le_of (i : ℕ) (hi : 1 ≤ i) {K : ℝ} (v : Point d)
    (hv : ‖v‖ = 1) (hK : ∀ x, ‖iteratedFDeriv ℝ i S.a x‖ ≤ K) (x : Point d) :
    ‖iteratedFDeriv ℝ i (fun y => y + S.a y • v) x‖ ≤ 1 + K := by
  have h1 : ContDiffAt ℝ (i : ℕ∞ω) (fun y => S.a y • v) x :=
    ((S.smooth.smul contDiff_const).of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ (i : ℕ∞ω) (id : Point d → Point d) x := contDiffAt_id
  change ‖iteratedFDeriv ℝ i (id + fun y => S.a y • v) x‖ ≤ 1 + K
  rw [iteratedFDeriv_add_apply h2 h1]
  refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_id_le i hi x) ?_)
  have h3 := (ContinuousLinearMap.toSpanSingleton ℝ v).norm_iteratedFDeriv_comp_left
    (f := S.a) (x := x) (N := ((⊤ : ℕ∞) : ℕ∞ω)) (n := i) S.smooth.contDiffAt
    (by exact_mod_cast le_top)
  rw [ContinuousLinearMap.norm_toSpanSingleton, hv, one_mul] at h3
  exact h3.trans (hK x)

/-- Uniform bounds of the derivatives of `down` and `up`. -/
theorem exists_bound_maps (n : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ x,
    ‖iteratedFDeriv ℝ i S.up x‖ ≤ K ∧ ‖iteratedFDeriv ℝ i S.down x‖ ≤ K := by
  choose K hK using S.bound
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), |K i|, ?_, fun i hi hin x => ?_⟩
  · have := Finset.sum_nonneg (s := Finset.range (n + 1)) fun i _ => abs_nonneg (K i)
    linarith
  have hle : K i ≤ ∑ i ∈ Finset.range (n + 1), |K i| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg (K i))
      (Finset.mem_range.2 (by omega)))
  have hdown : S.down = fun y => y + S.a y • (-S.ν) := by
    funext y; rw [down, smul_neg, ← sub_eq_add_neg]
  constructor
  · exact (norm_iteratedFDeriv_add_le_of S i hi S.ν S.unit (hK i) x).trans (by linarith)
  · rw [hdown]
    exact (norm_iteratedFDeriv_add_le_of S i hi (-S.ν) (by rw [norm_neg, S.unit]) (hK i) x).trans
      (by linarith)

/-! ### The Jacobian of `down` -/

/-- The entries of the derivative of `down`, evaluated at the image point. -/
def jac (y : Point d) (i k : Fin d) : ℝ :=
  (if i = k then 1 else 0) - S.ν i * fderiv ℝ S.a y (basis k)

theorem contDiff_jac (i k : Fin d) : ContDiff ℝ ∞ (fun y => S.jac y i k) :=
  contDiff_const.sub (contDiff_const.mul
    ((S.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))

theorem exists_bound_jac (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i k, ∀ j ≤ n, ∀ y,
    ‖iteratedFDeriv ℝ j (fun y => S.jac y i k) y‖ ≤ K := by
  choose K hK using S.bound
  set T := ∑ i ∈ Finset.range (n + 2), |K i| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => abs_nonneg (K i)
  have hle : ∀ i, i < n + 2 → ∀ y, ‖iteratedFDeriv ℝ i S.a y‖ ≤ T := fun i hi y =>
    (hK i y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|)
      (fun i _ => abs_nonneg (K i)) (Finset.mem_range.2 hi)))
  refine ⟨1 + T, by linarith, fun i k j hj y => ?_⟩
  have hν : |S.ν i| ≤ 1 := by
    have := PiLp.norm_apply_le S.ν i
    rwa [S.unit, Real.norm_eq_abs] at this
  have hb : ‖basis k‖ = 1 := by simp [basis]
  have hfd : ContDiff ℝ ∞ (fun y => fderiv ℝ S.a y (basis k)) :=
    (S.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hg : ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ S.a y (basis k)) y‖ ≤ T := by
    have h := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ S.a) (c := basis k)
      (x := y) (N := ((⊤ : ℕ∞) : ℕ∞ω)) (n := j) (S.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt
      (by exact_mod_cast le_top)
    rw [hb, one_mul, norm_iteratedFDeriv_fderiv] at h
    exact h.trans (hle (j + 1) (by omega) y)
  have hsm : (fun y => S.jac y i k) = (fun _ => if i = k then (1 : ℝ) else 0) -
      (S.ν i • fun y => fderiv ℝ S.a y (basis k)) := rfl
  have hat : ContDiffAt ℝ (j : ℕ∞ω) (fun y => fderiv ℝ S.a y (basis k)) y :=
    (hfd.of_le (by exact_mod_cast le_top)).contDiffAt
  have hat' : ContDiffAt ℝ (j : ℕ∞ω) (S.ν i • fun y => fderiv ℝ S.a y (basis k)) y :=
    hat.const_smul (S.ν i)
  rw [hsm, iteratedFDeriv_sub_apply contDiffAt_const hat',
    iteratedFDeriv_const_smul_apply hat]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · cases j with
    | zero => rw [norm_iteratedFDeriv_zero]; split <;> simp
    | succ j => rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hν hg (norm_nonneg _) zero_le_one).trans_eq (one_mul T)

/-! ### The transported tensor -/

/-- The coefficient of the transported equation, `J A Jᵀ` composed with `up`. -/
def coeff (A : Coeff d m) : Coeff d m := fun y i j => Matrix.of fun α β =>
  ∑ k, ∑ l, S.jac y i k * A (S.up y) k l α β * S.jac y j l

private theorem energyForm_coeff (A : Coeff d m) (y : Point d) (ξ : Fin d → Fin m → ℝ) :
    energyForm (S.coeff A) y ξ =
      energyForm A (S.up y) (fun k α => ∑ i, S.jac y i k * ξ i α) := by
  have hrot : ∀ F : Fin d → Fin d → Fin m → Fin m → Fin d → Fin d → ℝ,
      (∑ i, ∑ j, ∑ α, ∑ β, ∑ k, ∑ l, F i j α β k l) =
        ∑ k, ∑ l, ∑ α, ∑ β, ∑ j, ∑ i, F i j α β k l := by
    intro F
    let e : (Fin d × Fin d × Fin m × Fin m × Fin d × Fin d) ≃
        (Fin d × Fin d × Fin m × Fin m × Fin d × Fin d) :=
      { toFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1, p.1)
        invFun := fun p => (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.1, p.2.1)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    have := Equiv.sum_comp e (fun p => F p.2.2.2.2.2 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.1 p.2.1)
    simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using this
  have hl : energyForm (S.coeff A) y ξ = ∑ i, ∑ j, ∑ α, ∑ β, ∑ k, ∑ l,
      ξ i α * (S.jac y i k * A (S.up y) k l α β * S.jac y j l) * ξ j β := by
    simp only [energyForm, coeff, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  have hr : energyForm A (S.up y) (fun k α => ∑ i, S.jac y i k * ξ i α) =
      ∑ k, ∑ l, ∑ α, ∑ β, ∑ j, ∑ i,
        ξ i α * (S.jac y i k * A (S.up y) k l α β * S.jac y j l) * ξ j β := by
    simp only [energyForm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hl, hr]
  exact hrot _

private theorem normSq_bounds {W : ℝ} (hW : ∀ y, ‖fderiv ℝ S.a y‖ ≤ W) (y : Point d)
    (ξ : Fin d → Fin m → ℝ) :
    gradientNormSq (fun k α => ∑ i, S.jac y i k * ξ i α) ≤ (1 + W) ^ 2 * gradientNormSq ξ ∧
      gradientNormSq ξ ≤ (1 + W) ^ 2 * gradientNormSq (fun k α => ∑ i, S.jac y i k * ξ i α) := by
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW y)
  have key : ∀ α : Fin m, (∑ k, (∑ i, S.jac y i k * ξ i α) ^ 2) ≤ (1 + W) ^ 2 * ∑ k, ξ k α ^ 2 ∧
      (∑ k, ξ k α ^ 2) ≤ (1 + W) ^ 2 * ∑ k, (∑ i, S.jac y i k * ξ i α) ^ 2 := by
    intro α
    set x : Point d := vec fun i => ξ i α with hx
    set η : Point d := vec fun k => ∑ i, S.jac y i k * ξ i α with hη
    have hsq : ∀ f : Fin d → ℝ, ‖(vec f : Point d)‖ ^ 2 = ∑ k, f k ^ 2 := fun f => by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have hrel : η = x - inner ℝ S.ν x • S.grad y := by
      ext k
      have h1 : inner ℝ S.ν x = ∑ i, S.ν i * ξ i α := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ => by simp [hx, vec, mul_comm]
      have h2 : η k = ∑ i, S.jac y i k * ξ i α := rfl
      have h3 : x k = ξ k α := rfl
      rw [PiLp.sub_apply, PiLp.smul_apply, h2, h3, h1, grad_apply, smul_eq_mul]
      simp only [jac, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hνη : inner ℝ S.ν η = inner ℝ S.ν x := by
      rw [hrel, inner_sub_right, real_inner_smul_right, real_inner_comm (S.grad y),
        inner_grad_ν, mul_zero, sub_zero]
    have hg : ‖S.grad y‖ ≤ W := (S.norm_grad y).trans_le (hW y)
    have hbound : ∀ z : Point d, ‖inner ℝ S.ν z • S.grad y‖ ≤ W * ‖z‖ := by
      intro z
      rw [norm_smul, mul_comm W]
      refine mul_le_mul ?_ hg (norm_nonneg _) (norm_nonneg _)
      have := norm_inner_le_norm (𝕜 := ℝ) S.ν z
      rwa [S.unit, one_mul] at this
    have h1 : ‖η‖ ≤ (1 + W) * ‖x‖ := by
      rw [hrel]
      exact (norm_sub_le _ _).trans (by linarith [hbound x])
    have h2 : ‖x‖ ≤ (1 + W) * ‖η‖ := by
      have he : x = η + inner ℝ S.ν η • S.grad y := by rw [hνη, hrel, sub_add_cancel]
      calc ‖x‖ = ‖η + inner ℝ S.ν η • S.grad y‖ := congrArg norm he
        _ ≤ (1 + W) * ‖η‖ := (norm_add_le _ _).trans (by linarith [hbound η])
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, hη, hx, hsq, hsq] at h3
    rw [mul_pow, hη, hx, hsq, hsq] at h4
    exact ⟨h3, h4⟩
  unfold gradientNormSq
  constructor
  · rw [Finset.sum_comm, Finset.sum_comm (f := fun i α => ξ i α ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => (key α).1
  · rw [Finset.sum_comm, Finset.sum_comm (f := fun k α => (∑ i, S.jac y i k * ξ i α) ^ 2),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => (key α).2

theorem elliptic_coeff {W ell : ℝ} (hW : ∀ y, ‖fderiv ℝ S.a y‖ ≤ W) {A : Coeff d m}
    (hA : Elliptic ell A) : Elliptic (ell / (1 + W) ^ 2) (S.coeff A) := by
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  have hC : (0 : ℝ) < (1 + W) ^ 2 := by positivity
  have hell : 0 < ell := hA.1
  refine ⟨div_pos hell hC, fun y ξ => ?_⟩
  obtain ⟨h1, h2⟩ := normSq_bounds S hW y ξ
  obtain ⟨hlo, hup⟩ := hA.2 (S.up y) (fun k α => ∑ i, S.jac y i k * ξ i α)
  rw [energyForm_coeff]
  constructor
  · refine le_trans ?_ hlo
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    calc ell * gradientNormSq ξ ≤ ell * ((1 + W) ^ 2 *
          gradientNormSq (fun k α => ∑ i, S.jac y i k * ξ i α)) :=
          mul_le_mul_of_nonneg_left h2 hell.le
      _ = _ := by ring
  · refine hup.trans ?_
    rw [inv_div, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hell.le)

/-! ### The transported operator -/

private theorem flux_coeff (A : Coeff d m) {u : Field d m} {y : Point d}
    (hu : DifferentiableAt ℝ u (S.up y)) (i : Fin d) :
    flux (S.coeff A) (u ∘ S.up) i y = ∑ k, S.jac y i k • flux A u k (S.up y) := by
  have hd : ∀ j, derivCoord j (u ∘ S.up) y = derivCoord j u (S.up y) +
      fderiv ℝ S.a y (basis j) • fderiv ℝ u (S.up y) S.ν := by
    intro j
    rw [derivCoord, derivCoord, (hu.hasFDerivAt.comp y (S.hasFDerivAt_up y)).fderiv]
    simp [map_smul]
  have hchain : ∀ l, ∑ j, S.jac y j l • derivCoord j (u ∘ S.up) y = derivCoord l u (S.up y) := by
    intro l
    set D := fderiv ℝ u (S.up y) with hD
    have hν : ∑ j, S.ν j • derivCoord j u (S.up y) = D S.ν := by
      have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr S.ν
      conv_rhs => rw [← h]
      simp [map_sum, derivCoord, basis, hD]
    have h0 : ∑ j, S.ν j * fderiv ℝ S.a y (basis j) = 0 := by
      have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr S.ν
      have h' := congrArg (fderiv ℝ S.a y) h
      rw [fderiv_a_ν, map_sum] at h'
      simpa [basis] using h'
    have hsum : ∑ j, S.ν j • derivCoord j (u ∘ S.up) y = D S.ν := by
      simp only [hd, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, h0,
        zero_smul, add_zero]
      exact hν
    calc ∑ j, S.jac y j l • derivCoord j (u ∘ S.up) y
        = derivCoord l (u ∘ S.up) y -
            fderiv ℝ S.a y (basis l) • ∑ j, S.ν j • derivCoord j (u ∘ S.up) y := by
          simp only [jac, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum, smul_smul, mul_comm]
      _ = derivCoord l u (S.up y) := by rw [hsum, hd, add_sub_cancel_right]
  ext α
  have hc : ∀ l β, ∑ j, S.jac y j l * derivCoord j (u ∘ S.up) y β =
      derivCoord l u (S.up y) β := by
    intro l β
    have h := congrArg (fun v : Value m => v β) (hchain l)
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h
  have hr : (∑ k, S.jac y i k • flux A u k (S.up y)) α =
      ∑ k, S.jac y i k * ∑ l, ∑ β, A (S.up y) k l α β * derivCoord l u (S.up y) β := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hl : (flux (S.coeff A) (u ∘ S.up) i y) α = ∑ j, ∑ β,
      (∑ k, ∑ l, S.jac y i k * A (S.up y) k l α β * S.jac y j l) *
        derivCoord j (u ∘ S.up) y β := rfl
  rw [hl, hr]
  simp only [← hc, Finset.mul_sum, Finset.sum_mul]
  have hrot : ∀ F : Fin d → Fin m → Fin d → Fin d → ℝ,
      (∑ j, ∑ β, ∑ k, ∑ l, F j β k l) = ∑ k, ∑ l, ∑ β, ∑ j, F j β k l := by
    intro F
    let e : (Fin d × Fin d × Fin m × Fin d) ≃ (Fin d × Fin m × Fin d × Fin d) :=
      { toFun := fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1)
        invFun := fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    have := Equiv.sum_comp e (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using this.symm
  rw [hrot]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by ring

/-- The transported function solves the transported equation. -/
theorem ellipticOp_coeff {A : Coeff d m} {u : Field d m} {U : Set (Point d)} (hU : IsOpen U)
    (hA : ∀ i j α β, ContDiffOn ℝ ∞ (fun x => A x i j α β) U) (hu : ContDiffOn ℝ ∞ u U)
    {y : Point d} (hy : S.up y ∈ U) :
    ellipticOp (S.coeff A) (u ∘ S.up) y = ellipticOp A u (S.up y) := by
  have hdu : ∀ x ∈ U, DifferentiableAt ℝ u x := fun x hx =>
    (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hf : ∀ k, DifferentiableAt ℝ (flux A u k) (S.up y) := by
    intro k
    have h : ContDiffOn ℝ ∞ (flux A u k) U := by
      refine (contDiffOn_piLp 2).2 fun α => ?_
      change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, A x k j α β * derivCoord j u x β) U
      refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ => (hA k j α β).mul ?_
      have h1 : ContDiffOn ℝ ∞ (fun x => derivCoord j u x) U :=
        (hu.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
      exact (contDiffOn_piLp 2).1 h1 β
    exact (h.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  set V : Point d → Value m := fun z => ∑ k, fderiv ℝ S.a z (basis k) • flux A u k (S.up z) with hV
  have hfup : ∀ k, DifferentiableAt ℝ (fun z => flux A u k (S.up z)) y := fun k =>
    (hf k).comp y (S.hasFDerivAt_up y).differentiableAt
  have hw : ∀ k, DifferentiableAt ℝ (fun z => fderiv ℝ S.a z (basis k)) y := fun k =>
    (((S.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
      (by simp)) y
  have hVd : DifferentiableAt ℝ V y := by
    rw [hV]
    exact DifferentiableAt.fun_sum fun k _ => (hw k).smul (hfup k)
  have hflux : ∀ i, flux (S.coeff A) (u ∘ S.up) i =ᶠ[𝓝 y]
      fun z => flux A u i (S.up z) - S.ν i • V z := by
    intro i
    filter_upwards [(hU.preimage S.contDiff_up.continuous).mem_nhds hy] with z hz
    rw [flux_coeff S A (hdu _ hz)]
    simp only [jac, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hV, Finset.smul_sum, smul_smul]
  have hder : ∀ i, derivCoord i (flux (S.coeff A) (u ∘ S.up) i) y =
      derivCoord i (flux A u i) (S.up y) +
        fderiv ℝ S.a y (basis i) • fderiv ℝ (flux A u i) (S.up y) S.ν -
        S.ν i • fderiv ℝ V y (basis i) := by
    intro i
    have h1 := (hf i).hasFDerivAt.comp y (S.hasFDerivAt_up y)
    have h2 := h1.sub (hVd.hasFDerivAt.const_smul (S.ν i))
    have h3 : HasFDerivAt (fun z => flux A u i (S.up z) - S.ν i • V z) _ y := h2
    rw [derivCoord, derivCoord, (hflux i).fderiv_eq, h3.fderiv]
    simp [map_smul]
  have hVν : fderiv ℝ V y S.ν =
      ∑ k, fderiv ℝ S.a y (basis k) • fderiv ℝ (flux A u k) (S.up y) S.ν := by
    have h2 : ∀ z : Point d, HasDerivAt (fun t : ℝ => z + t • S.ν) S.ν 0 := fun z => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const S.ν).const_add z
    have h3 : HasFDerivAt V (fderiv ℝ V y) (y + (0 : ℝ) • S.ν) := by
      simpa using hVd.hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0 : ℝ) (h2 y)
    have h5 : (V ∘ fun t : ℝ => y + t • S.ν) = fun t : ℝ =>
        ∑ k, fderiv ℝ S.a y (basis k) • flux A u k (S.up y + t • S.ν) := by
      funext t
      have hg : ∀ k, fderiv ℝ S.a (y + t • S.ν) (basis k) = fderiv ℝ S.a y (basis k) := by
        intro k
        rw [← grad_apply, ← grad_apply, grad_along]
      simp only [Function.comp_apply, hV, hg, up_add]
    have h6 : HasDerivAt (fun t : ℝ =>
        ∑ k, fderiv ℝ S.a y (basis k) • flux A u k (S.up y + t • S.ν))
        (∑ k, fderiv ℝ S.a y (basis k) • fderiv ℝ (flux A u k) (S.up y) S.ν) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have h7 : HasFDerivAt (flux A u k) (fderiv ℝ (flux A u k) (S.up y))
          (S.up y + (0 : ℝ) • S.ν) := by simpa using (hf k).hasFDerivAt
      exact (h7.comp_hasDerivAt (0 : ℝ) (h2 (S.up y))).const_smul (fderiv ℝ S.a y (basis k))
    rw [h5] at h4
    exact h4.unique h6
  have hsum : ∑ i, S.ν i • fderiv ℝ V y (basis i) = fderiv ℝ V y S.ν := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr S.ν
    conv_rhs => rw [← h]
    simp [map_sum, basis]
  simp only [ellipticOp, hder, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, hVν,
    add_sub_cancel_right]

end Shear

end BoundaryLayers.DomainElliptic
