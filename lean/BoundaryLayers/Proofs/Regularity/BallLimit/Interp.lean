/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Interpolation between two diagonal weights on a finite-dimensional space. -/

open ContinuousLinearMap (adjoint adjoint_inner_right)
open scoped BigOperators

namespace BoundaryLayers.BallLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- If `F` and `H² F H⁻²` have norms at most `a`, then `H F H⁻¹` has norm at most `a`. -/
theorem half_bound (F H H' : E →L[ℂ] E)
    (hH : ∀ x y, inner ℂ (H x) y = inner ℂ x (H y))
    (hH' : ∀ x y, inner ℂ (H' x) y = inner ℂ x (H' y))
    (h1 : ∀ x, H (H' x) = x) {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ x, ‖F x‖ ≤ a * ‖x‖) (hD : ∀ x, ‖H (H (F (H' (H' x))))‖ ≤ a * ‖x‖) (x : E) :
    ‖H (F (H' x))‖ ≤ a * ‖x‖ := by
  have := FiniteDimensional.complete ℂ E
  set G : E →L[ℂ] E := H.comp (F.comp H') with hG
  suffices h : ‖G‖ ≤ a by exact G.le_of_opNorm_le h x
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ContinuousLinearMap.opNorm_le_bound _ ha fun x => by
      rw [Subsingleton.elim x 0, map_zero, norm_zero, mul_zero]
  have := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) G.continuous.norm.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa using hv
  have hGv : ‖G‖ = ‖G v‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_)
      ((G.le_opNorm v).trans (by rw [hv1, mul_one]))
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hu : (‖y‖⁻¹ : ℂ) • y ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, hy']
    have h : ‖G ((‖y‖⁻¹ : ℂ) • y)‖ ≤ ‖G v‖ := hmax hu
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_le_iff₀ (norm_pos_iff.mpr hy)] at h
    rwa [mul_comm]
  set c : ℝ := ‖G‖ ^ 2 with hc
  have heig : adjoint G (G v) = (c : ℂ) • v := by
    have hre : (inner ℂ ((c : ℂ) • v) (adjoint G (G v))).re = c ^ 2 := by
      rw [adjoint_inner_right, map_smul, inner_smul_left, Complex.conj_ofReal,
        Complex.re_ofReal_mul]
      have : (inner ℂ (G v) (G v)).re = ‖G v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (G v)
      rw [this, ← hGv, ← hc, sq]
    have hle : ‖adjoint G (G v)‖ ≤ c := by
      refine ((adjoint G).le_opNorm _).trans (le_of_eq ?_)
      rw [LinearIsometryEquiv.norm_map, ← hGv, hc, sq]
    have hcv : ‖(c : ℂ) • v‖ = c := by
      rw [norm_smul, Complex.norm_real, hv1, mul_one, Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : ‖(c : ℂ) • v - adjoint G (G v)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hcv]
      change c ^ 2 - 2 * (inner ℂ ((c : ℂ) • v) (adjoint G (G v))).re + _ ≤ 0
      rw [hre]
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith
    have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h0 (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  set w := H' v with hw
  have hwv : H w = v := h1 v
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [h, map_zero] at hwv
    rw [← hwv, norm_zero] at hv1
    exact zero_ne_one hv1
  have hkey (y : E) : inner ℂ (H (H (F (H' (H' y))))) (F w) = (c : ℂ) * inner ℂ y w := by
    have hGy : G (H' y) = H (F (H' (H' y))) := rfl
    have hGv' : G v = H (F w) := rfl
    rw [hH, ← hGy, ← hGv', ← adjoint_inner_right G, heig, inner_smul_right, hH']
  have h := congrArg Complex.re (hkey w)
  rw [Complex.re_ofReal_mul] at h
  have hww : (inner ℂ w w).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [hww] at h
  have hb : c * ‖w‖ ^ 2 ≤ a ^ 2 * ‖w‖ ^ 2 := by
    rw [← h]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
    refine (mul_le_mul (hD w) (hF w) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_right hb (pow_pos hw0 2)) ha

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Multiplication by a real function on a finite family. -/
noncomputable def scale (f : ι → ℝ) : PiLp 2 (fun _ : ι => V) →L[ℂ] PiLp 2 (fun _ : ι => V) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => V)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => (f k : ℂ) • PiLp.proj 2 (fun _ : ι => V) k)

omit [Fintype ι] in
theorem scale_apply (f : ι → ℝ) (x : PiLp 2 (fun _ : ι => V)) (k : ι) :
    scale f x k = (f k : ℂ) • x k := rfl

omit [Fintype ι] in
theorem scale_scale (f g : ι → ℝ) (x : PiLp 2 (fun _ : ι => V)) :
    scale f (scale g x) = scale (fun k => f k * g k) x := by
  refine PiLp.ext fun k => ?_
  simp only [scale_apply, smul_smul, Complex.ofReal_mul]

omit [Fintype ι] in
theorem scale_one {f : ι → ℝ} (hf : ∀ k, f k = 1) (x : PiLp 2 (fun _ : ι => V)) :
    scale f x = x := by
  refine PiLp.ext fun k => ?_
  rw [scale_apply, hf, Complex.ofReal_one, one_smul]

theorem scale_symm (f : ι → ℝ) (x y : PiLp 2 (fun _ : ι => V)) :
    inner ℂ (scale f x) y = inner ℂ x (scale f y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scale_apply, scale_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem norm_scale_sq (f : ι → ℝ) (x : PiLp 2 (fun _ : ι => V)) :
    ‖scale f x‖ ^ 2 = ∑ k, (f k * ‖x k‖) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scale_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]

/-- A bound with weights `α, β` and the same bound with weights `δα, δβ` give the bound with weights
`√δ α, √δ β`. -/
public theorem weight_interp [FiniteDimensional ℂ V]
    (T : PiLp 2 (fun _ : ι => V) →L[ℂ] PiLp 2 (fun _ : ι => V)) {α β δ : ι → ℝ}
    (hα : ∀ k, 0 < α k) (hδ : ∀ k, 0 < δ k) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ x, ∑ k, (β k * ‖T x k‖) ^ 2 ≤ C * ∑ k, (α k * ‖x k‖) ^ 2)
    (h2 : ∀ x, ∑ k, (δ k * β k * ‖T x k‖) ^ 2 ≤ C * ∑ k, (δ k * α k * ‖x k‖) ^ 2)
    (x : PiLp 2 (fun _ : ι => V)) :
    ∑ k, (√(δ k) * β k * ‖T x k‖) ^ 2 ≤ C * ∑ k, (√(δ k) * α k * ‖x k‖) ^ 2 := by
  set F := (scale β).comp (T.comp (scale fun k => (α k)⁻¹)) with hF
  have hs (k : ι) : √(δ k) ≠ 0 := (Real.sqrt_pos.mpr (hδ k)).ne'
  have hsq (k : ι) : √(δ k) * √(δ k) = δ k := Real.mul_self_sqrt (hδ k).le
  have hsC : √C ^ 2 = C := Real.sq_sqrt hC
  have key (f g : ι → ℝ) (y : PiLp 2 (fun _ : ι => V))
      (h : ∑ k, (f k * β k * ‖T (scale (fun k => (α k)⁻¹ * g k) y) k‖) ^ 2 ≤
        C * ∑ k, ‖y k‖ ^ 2) :
      ‖scale f (F (scale g y))‖ ≤ √C * ‖y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hsC, norm_scale_sq, PiLp.norm_sq_eq_of_L2 _ y]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
    have hk : F (scale g y) k = (β k : ℂ) • T (scale (fun k => (α k)⁻¹ * g k) y) k := by
      change scale β (T (scale (fun k => (α k)⁻¹) (scale g y))) k = _
      rw [scale_scale, scale_apply]
    rw [hk, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow,
      sq_abs, mul_assoc]
  have hF1 (y) : ‖F y‖ ≤ √C * ‖y‖ := by
    have h := key (fun _ => 1) (fun _ => 1) y ?_
    · rwa [scale_one (fun _ => rfl), scale_one (fun _ => rfl)] at h
    · simp only [one_mul, mul_one]
      refine (h1 _).trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun k _ => ?_)))
      rw [scale_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.mpr (hα k).le), mul_inv_cancel_left₀ (hα k).ne']
  have hF2 (y) : ‖scale (fun k => √(δ k)) (scale (fun k => √(δ k))
      (F (scale (fun k => (√(δ k))⁻¹) (scale (fun k => (√(δ k))⁻¹) y))))‖ ≤ √C * ‖y‖ := by
    rw [scale_scale, scale_scale]
    refine key _ _ y ?_
    simp only [hsq, ← mul_inv]
    refine (h2 _).trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun k _ => ?_)))
    rw [scale_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos (hα k) (hδ k)).le)]
    have := (hα k).ne'
    have := (hδ k).ne'
    field_simp
  have h := half_bound F (scale fun k => √(δ k)) (scale fun k => (√(δ k))⁻¹)
    (scale_symm _) (scale_symm _)
    (fun y => by rw [scale_scale, scale_one fun k => mul_inv_cancel₀ (hs k)])
    (Real.sqrt_nonneg C) hF1 hF2 (scale (fun k => √(δ k) * α k) x)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, hsC, norm_scale_sq (fun k => √(δ k) * α k)] at h'
  refine le_trans (le_of_eq ?_) h'
  have hx : F (scale (fun k => (√(δ k))⁻¹) (scale (fun k => √(δ k) * α k) x)) =
      scale β (T x) := by
    change scale β (T (scale (fun k => (α k)⁻¹) (scale (fun k => (√(δ k))⁻¹)
      (scale (fun k => √(δ k) * α k) x)))) = _
    rw [scale_scale, scale_scale]
    congr 2
    refine scale_one (fun k => ?_) x
    have := (hα k).ne'
    have := hs k
    field_simp
  rw [hx, scale_scale, norm_scale_sq]

end BoundaryLayers.BallLimit
