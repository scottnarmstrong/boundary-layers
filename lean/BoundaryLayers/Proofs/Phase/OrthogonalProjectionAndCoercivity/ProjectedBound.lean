/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Axis

/-! NOTE §5: residual coercivity for the lifted operator (SZ17 L565–585). -/

public section

namespace BoundaryLayers

theorem PhaseProjectedBound.proof : PhaseProjectedBound.Stmt := by
  intro ell M hell hM
  refine ⟨1 + (1 + M) / ell, by positivity, ?_⟩
  intro H _ _ A P hA hP hid hself x
  let y := P x
  let z := x - y
  have hy : P y = y := hid x
  have hx : x = y + z := by dsimp [z]; abel
  have hAz : ‖P (A z)‖ ≤ M * ‖z‖ := calc
    ‖P (A z)‖ ≤ ‖P‖ * ‖A z‖ := P.le_opNorm _
    _ ≤ ‖A z‖ := by nlinarith [norm_nonneg (A z)]
    _ ≤ ‖A‖ * ‖z‖ := A.le_opNorm _
    _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right hA.1 (norm_nonneg _)
  have hinner : inner ℂ y (A y) = inner ℂ y (P (A x) - P (A z)) := by
    have he : P (A x) - P (A z) = P (A y) := by
      conv_lhs => rw [hx]
      simp
    rw [he, ← hself, hy]
  have hb : ell * ‖y‖ ^ 2 ≤ ‖y‖ * (‖P (A x)‖ + M * ‖z‖) := calc
    _ ≤ (inner ℂ y (A y)).re := hA.2 y
    _ = (inner ℂ y (P (A x) - P (A z))).re := by rw [hinner]
    _ ≤ ‖y‖ * ‖P (A x) - P (A z)‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖y‖ * (‖P (A x)‖ + M * ‖z‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right hAz _))
        (norm_nonneg _)
  have hb' : ell * ‖y‖ ≤ ‖P (A x)‖ + M * ‖z‖ := by
    by_cases h : ‖y‖ = 0
    · rw [h, mul_zero]
      positivity
    · apply le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (norm_nonneg y) (Ne.symm h))
      nlinarith only [hb]
  have htri : ‖x‖ ≤ ‖y‖ + ‖z‖ := by
    conv_lhs => rw [hx]
    exact norm_add_le _ _
  have hyb : ‖y‖ ≤ (‖P (A x)‖ + M * ‖z‖) / ell := by
    apply (le_div_iff₀ hell).2
    linarith only [hb']
  change ‖x‖ ≤ (1 + (1 + M) / ell) * (‖z‖ + ‖P (A x)‖)
  apply htri.trans
  calc
    ‖y‖ + ‖z‖ ≤ (‖P (A x)‖ + M * ‖z‖) / ell + ‖z‖ :=
      add_le_add_left hyb _
    _ ≤ ((1 + M) * (‖z‖ + ‖P (A x)‖)) / ell +
        (‖z‖ + ‖P (A x)‖) := by
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ hell.le
        nlinarith [norm_nonneg z, norm_nonneg (P (A x)),
          mul_nonneg hM (norm_nonneg (P (A x)))]
      · exact le_add_of_nonneg_right (norm_nonneg _)
    _ = _ := by ring

end BoundaryLayers
