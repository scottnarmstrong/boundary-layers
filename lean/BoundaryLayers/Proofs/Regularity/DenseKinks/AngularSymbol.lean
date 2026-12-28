/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannAngular
import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannTestDerivative
import all BoundaryLayers.Proofs.Regularity.Symbol.Scalar

/-! The scalar angular symbol and Neumann prefactor. -/

open Filter Set ContinuousLinearMap
open scoped Topology BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- The square of the scalar inverse-symbol denominator. -/
@[expose] public def angularDiscriminant (H : Tensor d 1) (n z : Point d) : ℝ :=
  scalarForm H n n * scalarForm H z z - scalarForm H n z ^ 2

/-- The derivative of the discriminant in a tangent direction. -/
@[expose] public def angularDiscriminantSlope (H : Tensor d 1) (n z w : Point d) : ℝ :=
  scalarForm H n n * (scalarForm H w z + scalarForm H z w) -
    2 * scalarForm H n z * scalarForm H n w

public theorem analytic_scalar_form {H : ℝ → Tensor d 1} {η : ℝ}
    (hH : ∀ i j, AnalyticAt ℝ (fun t => H t i j 0 0) η) (z w : Point d) :
    AnalyticAt ℝ (fun t => scalarForm (H t) z w) η :=
  Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    ((analyticAt_const (v := z i)).mul (hH i j)).mul (analyticAt_const (v := w j))

public theorem analytic_angular_discriminant {H : ℝ → Tensor d 1} {η : ℝ}
    (hH : ∀ i j, AnalyticAt ℝ (fun t => H t i j 0 0) η) (n z : Point d) :
    AnalyticAt ℝ (fun t => angularDiscriminant (H t) n z) η :=
  ((analytic_scalar_form hH n n).mul (analytic_scalar_form hH z z)).sub
    ((analytic_scalar_form hH n z).pow 2)

public theorem analytic_angular_discriminant_slope {H : ℝ → Tensor d 1} {η : ℝ}
    (hH : ∀ i j, AnalyticAt ℝ (fun t => H t i j 0 0) η) (n z w : Point d) :
    AnalyticAt ℝ (fun t => angularDiscriminantSlope (H t) n z w) η :=
  ((analytic_scalar_form hH n n).mul
    ((analytic_scalar_form hH w z).add (analytic_scalar_form hH z w))).sub
      (((analyticAt_const (v := (2 : ℝ))).mul (analytic_scalar_form hH n z)).mul
        (analytic_scalar_form hH n w))

public theorem normalBlock_scalar (H : Tensor d 1) (n : Point d) :
    (normalBlock H n).det = scalarForm H n n := by
  rw [Matrix.det_fin_one]
  rfl

public theorem neumannPrefactor_scalar (H : Tensor d 1) (n : Point d) (i : Fin d) :
    neumannPrefactor H n i 0 0 = (∑ j, n j * H i j 0 0) / scalarForm H n n := by
  simp only [neumannPrefactor, Matrix.mul_apply, Fin.sum_univ_one, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.adjugate_fin_one,
    Matrix.one_apply_eq, mul_one, normalBlock_scalar, Ring.inverse_eq_inv, div_eq_mul_inv]

public theorem analytic_neumannPrefactor {H : ℝ → Tensor d 1} {η : ℝ}
    (hH : ∀ i j, AnalyticAt ℝ (fun t => H t i j 0 0) η)
    (n : Point d) (i : Fin d) (hn : IsUnit (normalBlock (H η) n).det) :
    AnalyticAt ℝ (fun t => neumannPrefactor (H t) n i 0 0) η := by
  simp_rw [neumannPrefactor_scalar]
  apply (Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_const (v := n j)).mul (hH i j)).div
    (analytic_scalar_form hH n n)
  exact (normalBlock_scalar (H η) n) ▸ hn.ne_zero

public theorem scalarForm_at_identity {a : Point d → ℝ}
    {χ χstar : Corrector d 1} {H : Tensor d 1}
    (h : HasCells (denseCoefficient a 0) χ χstar H) (z w : Point d) :
    scalarForm H z w = inner ℝ z w := by
  unfold scalarForm
  simp_rw [identity_effective_entry h]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [basis, mul_comm]
  · intro j _ hji
    simp [basis, hji]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

public theorem neumannPrefactor_at_identity {a : Point d → ℝ}
    {χ χstar : Corrector d 1} {H : Tensor d 1}
    (h : HasCells (denseCoefficient a 0) χ χstar H)
    {n : Point d} (hn : ‖n‖ = 1) (i : Fin d) :
    neumannPrefactor H n i 0 0 = n i := by
  rw [neumannPrefactor_scalar, scalarForm_at_identity h, real_inner_self_eq_norm_sq, hn,
    one_pow, div_one, Finset.sum_eq_single i]
  · simp [identity_effective_entry h, basis]
  · intro j _ hji
    simp [identity_effective_entry h, basis, hji]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

/-- The scalar form as a continuous bilinear map in its spatial arguments. -/
public def scalarBilinear (H : Tensor d 1) : Point d →L[ℝ] Point d →L[ℝ] ℝ :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (∑ j, H i j 0 0 • EuclideanSpace.proj (𝕜 := ℝ) j)

public theorem scalarBilinear_apply (H : Tensor d 1) (z w : Point d) :
    scalarBilinear H z w = scalarForm H z w := by
  simp only [scalarBilinear, sum_apply, smulRight_apply, smul_apply, smul_eq_mul,
    scalarForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change z i * (H i j 0 0 * w j) = z i * H i j 0 0 * w j
    ring

public theorem angularDiscriminant_smul (H : Tensor d 1) (n z : Point d) (r : ℝ) :
    angularDiscriminant H n (r • z) = r ^ 2 * angularDiscriminant H n z := by
  simp only [angularDiscriminant, ← scalarBilinear_apply, map_smul, smul_apply,
    smul_eq_mul]
  ring

public theorem angularDiscriminant_pos_of_tangent
    {H : Tensor d 1} {ell : ℝ} (he : Elliptic ell (fun _ => H))
    (hH : ∀ i j, H i j = H j i)
    {n z : Point d} (hn : ‖n‖ = 1) (hz : z ≠ 0) (ho : inner ℝ n z = 0) :
    0 < angularDiscriminant H n z := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let w := ‖z‖⁻¹ • z
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
  have hp : inner ℝ n w = 0 := by rw [real_inner_smul_right, ho, mul_zero]
  have hpos := scalarSymbol_pos he hH n w hn hw hp
  rw [← show ‖z‖ • w = z from smul_inv_smul₀ hzn.ne' z, angularDiscriminant_smul]
  exact mul_pos (sq_pos_of_pos hzn) hpos

/-- The directional derivative of the discriminant agrees with its explicit
polarization formula. -/
public theorem angularDiscriminant_hasDerivAt (H : Tensor d 1) (n z w : Point d) :
    HasDerivAt (fun t : ℝ => angularDiscriminant H n (z + t • w))
      (angularDiscriminantSlope H n z w) 0 := by
  let M := scalarBilinear H
  have h (x y : Point d) : HasDerivAt (fun t : ℝ => M x (z + t • y)) (M x y) 0 := by
    have hh : HasDerivAt (fun t : ℝ => z + t • y) y 0 := by
      have hf := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const y)
      change HasDerivAt (fun t : ℝ => z + t • y) (0 + 1 • y) 0 at hf
      simpa only [zero_add, one_smul] using hf
    exact (M x).hasFDerivAt.comp_hasDerivAt 0 hh
  have hDiag : HasDerivAt (fun t : ℝ => M (z + t • w) (z + t • w))
      (M w z + M z w) 0 := by
    have hh := (h z w).add ((hasDerivAt_id (0 : ℝ)).mul (h w w))
    have h' := hh.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      change M (z + t • w) (z + t • w) = M z (z + t • w) + t * M w (z + t • w)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring)
    simpa only [id_eq, zero_smul, add_zero, zero_mul, one_mul, add_comm (M z w)] using h'
  have ht := (hDiag.const_mul (M n n)).sub ((h n w).pow 2)
  have ht' : HasDerivAt (fun t : ℝ => M n n * M (z + t • w) (z + t • w) - M n (z + t • w) ^ 2)
      _ 0 := ht
  simpa only [angularDiscriminant, angularDiscriminantSlope, M, scalarBilinear_apply,
    zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] using ht'

end BoundaryLayers.DenseKinks
