/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Ball

/-! Components of the operators of a finite layer on finitely many Fourier modes. -/

open ContinuousLinearMap
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.BallLimit

variable {d m : ℕ} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

public theorem extend_apply (S : Finset (PhaseMode d)) (x : ModeArray S H) (j : PhaseMode d) :
    arrayExtend S H x j = if h : j ∈ S then x ⟨j, h⟩ else 0 := by
  have hx : arrayExtend S H x = ∑ k : S, lp.single 2 k.1 (x k) := by
    simp [arrayExtend, sum_apply]
  rw [hx, lp.coeFn_sum, Finset.sum_apply]
  split
  next h =>
    rw [Finset.sum_eq_single ⟨j, h⟩]
    · rw [lp.single_apply_self]
    · intro k _ hk
      exact lp.single_apply_ne _ _ _ fun he => hk (Subtype.ext he.symm)
    · simp
  next h =>
    refine Finset.sum_eq_zero fun k _ => ?_
    exact lp.single_apply_ne _ _ _ fun (he : j = k.1) => h (he ▸ k.2)

public theorem extend_of_mem (S : Finset (PhaseMode d)) (x : ModeArray S H) {j : PhaseMode d}
    (h : j ∈ S) : arrayExtend S H x j = x ⟨j, h⟩ := by
  rw [extend_apply, dite_eq_left h]

public theorem extend_of_notMem (S : Finset (PhaseMode d)) (x : ModeArray S H) {j : PhaseMode d}
    (h : j ∉ S) : arrayExtend S H x j = 0 := by
  rw [extend_apply, dite_eq_right h]

public theorem inner_extend [CompleteSpace H] (S : Finset (PhaseMode d)) (x : ModeArray S H)
    (y : PhaseSeq d H) :
    inner ℂ (arrayExtend S H x) y = ∑ k : S, inner ℂ (x k) (y k.1) := by
  have hx : arrayExtend S H x = ∑ k : S, lp.single 2 k.1 (x k) := by
    simp [arrayExtend, sum_apply]
  rw [hx, sum_inner]
  exact Finset.sum_congr rfl fun k _ => lp.inner_single_left _ _ _

public theorem restrict_apply [CompleteSpace H] (S : Finset (PhaseMode d)) (y : PhaseSeq d H)
    (k : S) : arrayRestrict S H y k = y k.1 := by
  have : arrayRestrict S H y = WithLp.toLp 2 (fun k : S => y k.1) := by
    refine ext_inner_left ℂ fun x => ?_
    rw [arrayRestrict, ContinuousLinearMap.adjoint_inner_right, inner_extend, PiLp.inner_apply]
  rw [this]

public theorem restrict_extend [CompleteSpace H] (S : Finset (PhaseMode d)) (x : ModeArray S H) :
    arrayRestrict S H (arrayExtend S H x) = x := by
  refine PiLp.ext fun k => ?_
  rw [restrict_apply, extend_of_mem S x k.2]

public theorem norm_extend [CompleteSpace H] (S : Finset (PhaseMode d)) (x : ModeArray S H) :
    ‖arrayExtend S H x‖ = ‖x‖ := by
  have h : inner ℂ (arrayExtend S H x) (arrayExtend S H x) = inner ℂ x x := by
    rw [inner_extend, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [extend_of_mem S x k.2]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, h]

public theorem norm_restrict_le [CompleteSpace H] (S : Finset (PhaseMode d)) :
    ‖arrayRestrict (d := d) S H‖ ≤ 1 := by
  rw [arrayRestrict, LinearIsometryEquiv.norm_map]
  exact opNorm_le_bound _ zero_le_one fun x => by rw [norm_extend, one_mul]

public theorem diag_apply (S : Finset (PhaseMode d)) (T : PhaseMode d → H →L[ℂ] H')
    (x : ModeArray S H) (k : S) : arrayDiag S T x k = T k.1 (x k) := rfl

public theorem adjoint_diag [CompleteSpace H] [CompleteSpace H'] [FiniteDimensional ℂ H]
    [FiniteDimensional ℂ H'] (S : Finset (PhaseMode d)) (T : PhaseMode d → H →L[ℂ] H') :
    ContinuousLinearMap.adjoint (arrayDiag S T) = arrayDiag S fun k => ContinuousLinearMap.adjoint
        (T k) := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_apply, diag_apply, ContinuousLinearMap.adjoint_inner_right]

public theorem norm_phaseNormal (a : Point d) (f : PhaseVec (Fin m)) :
    ‖phaseNormal a f‖ = ‖a‖ * ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq a,
    EuclideanSpace.norm_sq_eq f, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [phaseNormal, PiLp.toLp_apply, norm_mul, Complex.norm_real, mul_pow]

public theorem inner_phaseNormal (a : Point d) (f : PhaseVec (Fin m)) (e : PhaseGrad d m) :
    inner ℂ (phaseNormal a f) e = inner ℂ f (phaseContract a e) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phaseNormal, phaseContract, PiLp.toLp_apply, RCLike.inner_apply,
    Finset.sum_mul, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => by ring

public theorem norm_phaseContract_le (a : Point d) (e : PhaseGrad d m) :
    ‖phaseContract a e‖ ≤ ‖a‖ * ‖e‖ := by
  have h : ‖phaseContract a e‖ ^ 2 ≤ ‖a‖ * ‖e‖ * ‖phaseContract a e‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_phaseNormal]
    refine (re_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_phaseNormal]
    ring
  rcases (norm_nonneg (phaseContract a e)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

public theorem phaseNormal_zero_left (f : PhaseVec (Fin m)) :
    phaseNormal (0 : Point d) f = 0 := by
  rw [← norm_eq_zero, norm_phaseNormal, norm_zero, zero_mul]

public theorem adjoint_normalMap (n : Point d) (e : PhaseGrad d m) :
    ContinuousLinearMap.adjoint (normalMap (m := m) n) e = phaseContract n e := by
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_phaseNormal n f e

end BoundaryLayers.BallLimit
