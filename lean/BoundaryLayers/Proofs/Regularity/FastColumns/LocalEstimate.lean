/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.Near
public import BoundaryLayers.Proofs.Regularity.FastColumns.Perturbation
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! Uniform control of the diagonal operators after local continuation. -/

noncomputable section

open ContinuousLinearMap

namespace BoundaryLayers.FastColumns

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

public theorem diagonal_near {a b d : ℕ} {e : ℕ → ℕ} {K : ℝ} (hK : 2 ≤ K)
    {z x : E} {B : E → F →L[ℂ] F} {C : E → Y →L[ℂ] F}
    {T : E → Y →L[ℂ] Y} {X : E → F →L[ℂ] Y}
    (hB : PowerBound (Metric.ball z (K ^ b)⁻¹) K e B)
    (hT : PowerBound (Metric.ball z (K ^ b)⁻¹) K e T)
    (hX : PowerBound (Metric.ball z (K ^ b)⁻¹) K e X) (hX₀ : X z = 0)
    (hC : ‖C x‖ ≤ K ^ a) (hx : x ∈ Metric.ball z (K ^ (b + e 1 + (d + a + 1)))⁻¹) :
    ‖B x + (C x).comp (X x) - B z‖ ≤ (K ^ d)⁻¹ ∧
      ‖T z - (T x - (X x).comp (C x))‖ ≤ (K ^ d)⁻¹ ∧
      ‖X x‖ ≤ (K ^ d)⁻¹ := by
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 < K := by linarith
  let δ := (K ^ (d + a + 1))⁻¹
  have hδ : 0 ≤ δ := by positivity
  have nb : ‖B x - B z‖ ≤ δ := near_center hK₁ hB hx
  have nt : ‖T x - T z‖ ≤ δ := near_center hK₁ hT hx
  have nx : ‖X x‖ ≤ δ := by simpa only [hX₀, sub_zero] using near_center hK₁ hX hx
  have hd : δ + K ^ a * δ ≤ (K ^ d)⁻¹ := by
    have h₁ : 1 + K ^ a ≤ K ^ a * K := by
      have hka : 1 ≤ K ^ a := one_le_pow₀ hK₁
      have h := mul_le_mul_of_nonneg_left hK (pow_nonneg hK₀.le a)
      linarith
    calc
      _ = (1 + K ^ a) * δ := by ring
      _ ≤ K ^ a * K * δ := mul_le_mul_of_nonneg_right h₁ hδ
      _ = _ := by
        dsimp [δ]
        rw [pow_succ, pow_add, mul_inv, mul_inv]
        field_simp
  refine ⟨?_, ?_, nx.trans ((le_add_of_nonneg_right (by positivity)).trans hd)⟩
  · rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add nb ((opNorm_comp_le _ _).trans ?_)).trans hd)
    gcongr
  · rw [norm_sub_rev] at nt
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add nt ((opNorm_comp_le _ _).trans ?_)).trans hd)
    rw [mul_comm]
    gcongr

open NormedSpace in
public theorem decay_near_graph {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {A : F × F →L[ℂ] F × F} {X B : F →L[ℂ] F}
    {K : ℝ} {m d : ℕ} (hK : 2 ≤ K) (hm : 1 ≤ m) (hd : 2*m+2 ≤ d)
    (hA : GraphDissipative (K ^ m)⁻¹ (K ^ m) A) (hX : GraphInvariant A X)
    (hpos : ∀ f, 0 ≤ (inner ℂ f (X f)).re) (hn : ‖X‖ ≤ K ^ m)
    (hB : ‖B - graphGenerator A X‖ ≤ (K ^ d)⁻¹) (t : ℝ) (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • B)‖ ≤ K ^ (2*m+4) * Real.exp (-(t * (K ^ (2*m+4))⁻¹)) := by
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hR : 2 ≤ K ^ m := hK.trans (by simpa using pow_le_pow_right₀ hK₁ hm)
  have hbound : max 1 ‖X‖ * ‖B - graphGenerator A X‖ ≤ (4 * K ^ m)⁻¹ := by
    calc
      _ ≤ K ^ m * (K ^ d)⁻¹ := mul_le_mul (max_le (by linarith) hn) hB (norm_nonneg _) (by positivity)
      _ ≤ K ^ m * (K ^ (2*m+2))⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hK₀ _) (pow_le_pow_right₀ hK₁ hd)) (by positivity)
      _ = (K ^ 2 * K ^ m)⁻¹ := by
        rw [show 2*m+2 = m+(2+m) by omega, pow_add K m, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hK₀.ne'), one_mul, pow_add]
      _ ≤ _ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have h16 : (16 : ℝ) ≤ K ^ 4 := by
    have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hK 4
    norm_num at this ⊢
    exact this
  have ha : 4 * (2 * K ^ m) ^ 2 ≤ K ^ (2*m+4) := by
    rw [show 2*m+4 = m*2+4 by omega, pow_add, pow_mul]
    nlinarith [mul_le_mul_of_nonneg_right h16 (sq_nonneg (K ^ m))]
  refine (perturb_forward hR hA hX hpos hbound t ht).trans
    (mul_le_mul ha ?_ (Real.exp_pos _).le (by positivity))
  apply Real.exp_le_exp.mpr
  rw [div_eq_mul_inv]
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ ht
  refine inv_anti₀ (by positivity) ?_
  calc
    _ ≤ 4 * (2 * K ^ m) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (pow_nonneg hK₀.le m)]
    _ ≤ _ := ha

public theorem positive_near_flux {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {K : ℝ} {c b : ℕ} (hK : 2 ≤ K) (hb : c+1 ≤ b) (X : F →L[ℂ] F) (f v : F)
    (hpos : (K ^ c)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X f)).re)
    (hvn : ‖v‖ ≤ (K ^ (c+1))⁻¹ * ‖f‖) :
    (K ^ b)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X f + v)).re := by
  have hK₀ : 0 < K := by linarith
  have hsmall : (K ^ (c+1))⁻¹ ≤ (K ^ c)⁻¹ / 2 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_two hK) (by positivity)
  have hb' := inv_anti₀ (pow_pos hK₀ (c+1))
    (pow_le_pow_right₀ (show 1 ≤ K by linarith) hb)
  have hvRe : -(K ^ (c+1))⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f v).re := by
    have hinner := (abs_le.mp (Graphs.innerBound f v)).1
    have hv' := mul_le_mul_of_nonneg_left hvn (norm_nonneg f)
    nlinarith only [hinner, hv']
  rw [inner_add_right, Complex.add_re]
  have hineq := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖f‖)
  have hineq' := mul_le_mul_of_nonneg_right hb' (sq_nonneg ‖f‖)
  linarith only [hineq, hineq', hpos, hvRe]

end BoundaryLayers.FastColumns
