/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Abstract
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! Decay of small perturbations of the induced forward evolution. -/

noncomputable section

open ContinuousLinearMap NormedSpace

namespace BoundaryLayers.FastColumns

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

public theorem perturb_forward {A : F × F →L[ℂ] F × F} {X B : F →L[ℂ] F} {R : ℝ}
    (hR : 2 ≤ R) (hA : GraphDissipative R⁻¹ R A) (hX : GraphInvariant A X)
    (hpos : ∀ f, 0 ≤ (inner ℂ f (X f)).re)
    (hB : max 1 ‖X‖ * ‖B - graphGenerator A X‖ ≤ (4 * R)⁻¹) :
    ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • B)‖ ≤
      (4 * (2 * R) ^ 2) * Real.exp (-(t / (2 * (2 * R)))) := by
  have hR₀ : 0 < R := by linarith
  have hR' : 0 < 2 * R := by positivity
  let V := (ContinuousLinearMap.id ℂ F).prod X
  let D := V.comp ((B - graphGenerator A X).comp (fst ℂ F F))
  let M := A + D
  have hV : ‖V‖ ≤ max 1 ‖X‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro f
    change max ‖f‖ ‖X f‖ ≤ max 1 ‖X‖ * ‖f‖
    exact max_le (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ‖X‖) (norm_nonneg f))
      ((X.le_opNorm f).trans (mul_le_mul_of_nonneg_right (le_max_right 1 ‖X‖) (norm_nonneg f)))
  have hD : ‖D‖ ≤ (4 * R)⁻¹ := by
    apply opNorm_le_bound _ (by positivity)
    intro z
    change ‖V ((B - graphGenerator A X) z.1)‖ ≤ _
    calc
      _ ≤ max 1 ‖X‖ * ‖(B - graphGenerator A X) z.1‖ := V.le_of_opNorm_le hV _
      _ ≤ max 1 ‖X‖ * (‖B - graphGenerator A X‖ * ‖z‖) := by
        gcongr
        exact ((B - graphGenerator A X).le_opNorm _).trans (by gcongr; exact _root_.norm_fst_le z)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hhalf : R⁻¹ = (2 * R)⁻¹ + 2 * (4 * R)⁻¹ := by field_simp; norm_num
  have hnorm : ‖M‖ ≤ 2 * R := by
    have hi : (4 * R)⁻¹ ≤ R := (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
    change ‖A + D‖ ≤ _
    exact (norm_add_le A D).trans (by linarith [hA.1, hD.trans hi])
  have hdiss : GraphDissipative (2 * R)⁻¹ (2 * R) M := by
    refine ⟨hnorm, ?_⟩
    intro z
    have hnormZ : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := Graphs.normSq_le_sizeSq z
    have e₁ : (inner ℂ (D z).1 z.2).re ≤ (4 * R)⁻¹ * ‖z‖ * ‖z.2‖ :=
      (le_abs_self _).trans ((Graphs.innerBound _ _).trans (mul_le_mul_of_nonneg_right
        ((_root_.norm_fst_le _).trans (D.le_of_opNorm_le hD _)) (norm_nonneg _)))
    have e₂ : (inner ℂ z.1 (D z).2).re ≤ (4 * R)⁻¹ * ‖z‖ * ‖z.1‖ :=
      (le_abs_self _).trans ((Graphs.innerBound _ _).trans (by
        rw [mul_comm ‖z.1‖]
        exact mul_le_mul_of_nonneg_right ((_root_.norm_snd_le _).trans (D.le_of_opNorm_le hD _)) (norm_nonneg _)))
    have e : (inner ℂ (D z).1 z.2).re + (inner ℂ z.1 (D z).2).re ≤
        2 * (4 * R)⁻¹ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      have h₁ := mul_le_mul_of_nonneg_left (_root_.norm_fst_le z) (show 0 ≤ (4 * R)⁻¹ * ‖z‖ by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (_root_.norm_snd_le z) (show 0 ≤ (4 * R)⁻¹ * ‖z‖ by positivity)
      have h₃ := mul_le_mul_of_nonneg_left hnormZ (show 0 ≤ (4 * R)⁻¹ by positivity)
      linarith only [e₁, e₂, h₁, h₂, h₃]
    have eA := hA.2 z
    change (inner ℂ (A z).1 (z.2)).re + (inner ℂ (z.1) (A z).2).re ≤ _ at eA
    change (inner ℂ ((A z).1 + (D z).1) z.2).re +
      (inner ℂ z.1 ((A z).2 + (D z).2)).re ≤ _
    rw [hhalf, add_mul] at eA
    simp only [inner_add_left, inner_add_right, Complex.add_re]
    linarith only [e, eA]
  have hinter (f : F) : M (f, X f) = (B f, X (B f)) := by
    have hg : (A (f, X f)).1 = graphGenerator A X f := rfl
    have hh := hX f
    change (A (f, X f)).2 = X (graphGenerator A X f) at hh
    apply Prod.ext
    · change (A (f, X f)).1 + (B - graphGenerator A X) f = _
      rw [hg, sub_apply]
      abel
    · change (A (f, X f)).2 + X ((B - graphGenerator A X) f) = _
      rw [hh, sub_apply, map_sub]
      abel
  have hgen : graphGenerator M X = B := ContinuousLinearMap.ext fun f => congrArg Prod.fst (hinter f)
  have hinv : GraphInvariant M X := fun f => by simp only [hinter]
  intro t ht
  rw [← hgen]
  simpa only [Graphs.coefficient, inv_inv] using Graphs.graphPropagator hR' (by
      norm_num) (Graphs.dissForward hdiss) hinv
    (Graphs.positiveGraphStable hR' hdiss hinv hpos) t ht

end BoundaryLayers.FastColumns
