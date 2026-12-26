/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Axis

/-! NOTE §5, uniform real-axis bound.
Projected frequencies and the lifted gradient are from SZ17 L354–366 and L565–585. -/

open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

private theorem normal_norm {d m : ℕ} (v : Point d) (f : PhaseVec (Fin m)) :
    ‖phaseNormal v f‖ = ‖v‖ * ‖f‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [phaseNormal, PiLp.toLp_apply, norm_mul, Complex.norm_real, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]

private theorem frequency_bounds {d : ℕ} (n : Point d) (hn : ‖n‖ = 1)
    (hp : ∀ k ≠ 0, 0 < phaseP n k) (k : PhaseMode d) (τ : ℝ) :
    phaseP n k ≤ ‖phaseXi n k τ‖ ∧ 0 < ‖phaseXi n k τ‖ := by
  by_cases hk : k = 0
  · subst k
    have hz : phaseFreq (0 : PhaseMode d) = 0 := by
      have hz : lattice (0 : PhaseMode d) = 0 := by
        ext i
        change ((0 : ℤ) : ℝ) = 0
        simp
      simp [phaseFreq, hz]
    simp [phaseP, phaseXi, hz, project, hn]
  · have hproject : project n (phaseXi n k τ) = project n (phaseFreq k) := by
      simp only [phaseXi, ite_eq_right hk, project, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_smul]
      abel
    have hsq (v : Point d) : ‖project n v‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ n v) ^ 2 := by
      rw [project, norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right, real_inner_comm v n]
      ring
    have hle : phaseP n k ≤ ‖phaseXi n k τ‖ := by
      have h := hsq (phaseXi n k τ)
      rw [hproject, ← phaseP] at h
      nlinarith [norm_nonneg (phaseXi n k τ), hp k hk]
    exact ⟨hle, (hp k hk).trans_le hle⟩

private theorem flux_norm_le {d m : ℕ} (n : Point d) (hn : ‖n‖ = 1)
    (hp : ∀ k ≠ 0, 0 < phaseP n k) (k : PhaseMode d) (τ : ℝ)
    (q : PhaseVec (Fin m)) : ‖phaseAxisR n k τ q‖ ≤ ‖q‖ := by
  obtain ⟨hle, hpos⟩ := frequency_bounds n hn hp k τ
  have hp₀ : 0 ≤ phaseP n k := norm_nonneg _
  rw [phaseAxisR, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hp₀ (sq_nonneg _)), normal_norm]
  calc
    _ = (phaseP n k / ‖phaseXi n k τ‖) * ‖q‖ := by
      field_simp
    _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).2 (by simpa)) (norm_nonneg _)
    _ = _ := one_mul _

private theorem trace_norm_le {d m : ℕ} (n : Point d) (hn : ‖n‖ = 1)
    (τ : ℝ) (P : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hP : ∀ x k, P x k = phaseProj n k τ (x k)) (hPn : ‖P‖ ≤ 1)
    (k : PhaseMode d) (f : PhaseVec (Fin m)) :
    ‖phaseAxisF n k τ f‖ ≤ 2 * ‖f‖ := by
  classical
  let x : PhaseSeq d (PhaseGrad d m) := lp.single 2 k (phaseNormal n f)
  have hx : x k = phaseNormal n f := lp.single_apply_self _ _ _
  have hxn : ‖x‖ = ‖f‖ := by
    rw [show ‖x‖ = ‖phaseNormal n f‖ from lp.norm_single (by norm_num) _ _,
      normal_norm, hn, one_mul]
  have hp : ‖P x‖ ≤ ‖x‖ := (P.le_opNorm x).trans
    (by simpa using mul_le_mul_of_nonneg_right hPn (norm_nonneg x))
  calc
    ‖phaseAxisF n k τ f‖ = ‖(x - P x) k‖ := by
      change ‖phaseAxisF n k τ f‖ = ‖x k - P x k‖
      rw [hP, hx, phaseAxisF]
    _ ≤ ‖x - P x‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖x‖ + ‖P x‖ := norm_sub_le _ _
    _ ≤ 2 * ‖f‖ := by linarith

/-- The real-axis estimate from the two actual projected residual vectors.
NOTE §5. -/
public theorem PhaseAxisBound.of_inputs
    (hprojection : PhaseAxisProjection.Stmt) (hbound : PhaseProjectedBound.Stmt) :
    PhaseAxisBound.Stmt := by
  intro ell M hell hM
  obtain ⟨B, hB, hcoercive⟩ := hbound ell M hell hM
  refine ⟨(1 + M) * B * 2, by positivity, ?_⟩
  intro d m n hn hp A hA f q G hEq τ
  obtain ⟨P, hP, hPn, hPi, hPa⟩ := hprojection n hn hp τ
  have hF : ‖G τ - P (G τ)‖ ≤ ‖(2 : ℂ) • f‖ := by
    apply lp.norm_mono (by norm_num)
    intro k
    change ‖G τ k - P (G τ) k‖ ≤ ‖(2 : ℂ) • f k‖
    rw [hP, (hEq τ k).1, norm_smul]
    simpa using trace_norm_le n hn τ P hP hPn k (f k)
  have hR : ‖P (A (G τ))‖ ≤ ‖q‖ := by
    apply lp.norm_mono (by norm_num)
    intro k
    rw [hP, (hEq τ k).2]
    exact flux_norm_le n hn hp k τ (q k)
  have hF' : ‖G τ - P (G τ)‖ ≤ 2 * ‖f‖ := by
    simpa [norm_smul] using hF
  have hG := hcoercive _ A P hA hPn hPi hPa (G τ)
  have hAG : ‖A (G τ)‖ ≤ M * ‖G τ‖ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA.1 (norm_nonneg _))
  calc
    _ ≤ (1 + M) * ‖G τ‖ := by linarith
    _ ≤ (1 + M) * (B * (‖G τ - P (G τ)‖ + ‖P (A (G τ))‖)) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ ≤ (1 + M) * (B * (2 * ‖f‖ + ‖q‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hF' hR) hB.le)
        (by positivity)
    _ ≤ (1 + M) * B * 2 * (‖f‖ + ‖q‖) := by
      rw [mul_assoc, mul_assoc (1 + M)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hB.le (norm_nonneg q)]

end BoundaryLayers
