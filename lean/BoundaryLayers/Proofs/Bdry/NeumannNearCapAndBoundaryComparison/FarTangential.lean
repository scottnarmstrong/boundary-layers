/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
import BoundaryLayers.Proofs.Bdry.NeumannNearCapAndBoundaryComparison.SurfaceBounds
import BoundaryLayers.Proofs.Found.SurfaceIntegrationByParts.Main
import BoundaryLayers.Proofs.Cell.Rescaling.Rescaling
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main

/-! The far curved conormal is integrated by parts against the shifted adjoint.
SZ16 L2058–2076. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The far primitive has size proportional to the microscopic period. This
estimate uses the full tail of the derivative of the cutoff times the adjoint.
SZ16 L2061–2076. -/
public theorem comparisonFarTangential (Ω : Domain d) (hd : 2 ≤ d)
    (g w : Field d m) (i j : Fin d) (x : Point d) (R A B N : ℝ)
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hg : SmoothNear (boundary Ω) g) (hw : SmoothNear (boundary Ω) w)
    (hball : ∀ r > 0, surface Ω (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ (d - 1)))
    (hprimitive : ∀ y ∈ boundary Ω, ‖g y‖ ≤ B)
    (hgrad : ∀ y ∈ boundary Ω, y ∉ Metric.ball x R →
      ‖gradVec w y‖ ≤ N * (dist x y ^ d)⁻¹)
    (hzero : ∀ y ∈ boundary Ω ∩ Metric.ball x R, fderiv ℝ w y = 0) :
    Integrable (fun y => inner ℝ (fderiv ℝ g y (tangent (Ω.normal y) i j)) (w y)) (surface Ω) ∧
      |∫ y, inner ℝ (fderiv ℝ g y (tangent (Ω.normal y) i j)) (w y) ∂surface Ω| ≤
        (2 * B * N) * ((2 : ℝ) ^ d * A / R) := by
  obtain ⟨hf, hk, he⟩ := TangentialGreen.proof Ω hd i j g w hg hw
  refine ⟨hf, ?_⟩
  rw [he, abs_neg]
  let S := (Metric.ball x R)ᶜ
  let k := fun y => inner ℝ (g y) (fderiv ℝ w y (tangent (Ω.normal y) i j))
  let f := fun y => (dist x y ^ d)⁻¹
  obtain ⟨hi, htail⟩ := comparisonSurfaceTail (show 1 ≤ d by omega)
    (surface Ω) x R A hR hA hball
  have hface : ∀ᵐ y ∂surface Ω, y ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hvan : ∀ᵐ y ∂surface Ω, y ∉ S → k y = 0 := hface.mono fun y hy hn => by
    have hm : y ∈ Metric.ball x R := by simpa [S] using hn
    simp [k, hzero y ⟨hy, hm⟩]
  have hset : (∫ y, k y ∂surface Ω) = ∫ y in S, k y ∂surface Ω :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero hvan).symm
  have hpoint : ∀ᵐ y ∂(surface Ω).restrict S, |k y| ≤ (2 * B * N) * f y := by
    have hface' := ae_restrict_of_ae hface (s := S)
    filter_upwards [hface', ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy hs
    have hn := (InwardHalfSpace.proof Ω hd y hy).1
    have ht : ‖tangent (Ω.normal y) i j‖ ≤ 2 := by
      have hcoord (k : Fin d) : ‖Ω.normal y k‖ ≤ 1 :=
        (PiLp.norm_apply_le _ _).trans_eq hn
      unfold tangent
      exact (norm_sub_le _ _).trans (by
        simpa [norm_smul, basis, one_add_one_eq_two] using add_le_add (hcoord i) (hcoord j))
    have hder : ‖fderiv ℝ w y (tangent (Ω.normal y) i j)‖ ≤ 2 * ‖gradVec w y‖ :=
      (comparisonStackNorm (fderiv ℝ w y) _).trans
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    calc
      |k y| ≤ ‖g y‖ * ‖fderiv ℝ w y (tangent (Ω.normal y) i j)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ B * (2 * ‖gradVec w y‖) :=
        mul_le_mul (hprimitive y hy) hder (norm_nonneg _) hB
      _ ≤ B * (2 * (N * f y)) := by gcongr; exact hgrad y hy hs
      _ = _ := by ring
  change |∫ y, k y ∂surface Ω| ≤ _
  rw [hset]
  calc
    _ ≤ ∫ y in S, |k y| ∂surface Ω := abs_integral_le_integral_abs
    _ ≤ ∫ y in S, (2 * B * N) * f y ∂surface Ω :=
      integral_mono_ae hk.abs.integrableOn (hi.const_mul _) hpoint
    _ = (2 * B * N) * ∫ y in S, f y ∂surface Ω := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)

/-- Far curved remainder conormal, via the skew cell primitive.
SZ16 L749–754 and L2058–2076. -/
public theorem comparisonFarCell (Ω : Domain d) (hd : 2 ≤ d)
    {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m} {Φ : FluxPotential d m}
    (hΦ : HasFluxPotential A H χ Φ) (k : Fin d) (β : Fin m)
    (w : Field d m) (x : Point d) (ε R P B N : ℝ)
    (hε : 0 < ε) (hR : 0 < R) (hP : 0 ≤ P) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hw : SmoothNear (boundary Ω) w)
    (hball : ∀ r > 0, surface Ω (Metric.ball x r) ≤ ENNReal.ofReal (P * r ^ (d - 1)))
    (hprimitive : ∀ i j z, ‖Φ i j k β z‖ ≤ B)
    (hgrad : ∀ y ∈ boundary Ω, y ∉ Metric.ball x R →
      ‖gradVec w y‖ ≤ N * (dist x y ^ d)⁻¹)
    (hzero : ∀ y ∈ boundary Ω ∩ Metric.ball x R, fderiv ℝ w y = 0) :
    let F := fun y => inner ℝ (-∑ i, Ω.normal y i • fluxDefect A H χ i k β (ε⁻¹ • y)) (w y)
    Integrable F (surface Ω) ∧
      |∫ y, F y ∂surface Ω| ≤
        (d : ℝ) ^ 2 * (ε * B * N) * ((2 : ℝ) ^ d * P / R) := by
  dsimp only
  let f (i j : Fin d) : Field d m := fun y => (-ε / 2) • Φ j i k β (ε⁻¹ • y)
  have hf (i j : Fin d) : ContDiff ℝ ∞ (f i j) :=
    ((hΦ.1 j i k β).1.comp (contDiff_id.const_smul _)).const_smul _
  have hfB (i j : Fin d) (y : Point d) : ‖f i j y‖ ≤ ε * B / 2 := by
    rw [show f i j y = (-ε / 2) • Φ j i k β (ε⁻¹ • y) from rfl, norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : -ε / 2 ≤ 0)]
    linarith [mul_le_mul_of_nonneg_left (hprimitive j i (ε⁻¹ • y)) (show 0 ≤ ε / 2 by positivity)]
  have hpoint (y : Point d) :
      -∑ i, Ω.normal y i • fluxDefect A H χ i k β (ε⁻¹ • y) =
        ∑ i, ∑ j, fderiv ℝ (f i j) y (tangent (Ω.normal y) i j) := by
    have hskew j i : TorusSmooth (Φ j i k β) ∧ Φ j i k β = -(Φ i j k β) :=
      ⟨⟨(hΦ.1 j i k β).1, (hΦ.1 j i k β).2.1⟩, (hΦ.1 j i k β).2.2.2.2⟩
    have hdiv i : cellDiv (fun j => Φ j i k β) = fluxDefect A H χ i k β := by
      funext z
      exact (hΦ.2 i k β z).symm
    have h := CellTangentialFlux.proof d m (fun i => fluxDefect A H χ i k β)
      (fun j i => Φ j i k β) hskew hdiv (Ω.normal y) 0 y ε hε
    simp only [zero_add] at h
    rw [h, ← neg_smul]
    have hder (i j : Fin d) : fderiv ℝ (f i j) y =
        (-ε / 2) • fderiv ℝ (fun z => Φ j i k β (ε⁻¹ • z)) y := by
      have hh : ContDiff ℝ ∞ (fun z => Φ j i k β (ε⁻¹ • z)) :=
        (hΦ.1 j i k β).1.comp (contDiff_id.const_smul _)
      exact (((hh.differentiable (by simp) y).hasFDerivAt).const_smul (-ε / 2)).fderiv
    simp only [hder, smul_apply, Finset.smul_sum, neg_div]
  let g (i j : Fin d) (y : Point d) :=
    inner ℝ (fderiv ℝ (f i j) y (tangent (Ω.normal y) i j)) (w y)
  have hterm (i j : Fin d) := comparisonFarTangential Ω hd (f i j) w i j x R P
    (ε * B / 2) N hR hP (by positivity) hN
    ⟨univ, isOpen_univ, subset_univ _, (hf i j).contDiffOn⟩ hw hball
    (fun y _ => hfB i j y) hgrad hzero
  have hi : Integrable (fun y => ∑ i, ∑ j, g i j y) (surface Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hterm i j).1
  have heq (y : Point d) :
      inner ℝ (-∑ i, Ω.normal y i • fluxDefect A H χ i k β (ε⁻¹ • y)) (w y) =
        ∑ i, ∑ j, g i j y := by rw [hpoint, sum_inner]; simp only [g, sum_inner]
  simp_rw [heq]
  refine ⟨hi, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hterm i j).1)]
  simp_rw [integral_finsetSum _ (fun j _ => (hterm _ j).1)]
  calc
    _ ≤ ∑ i, |∑ j, ∫ y, g i j y ∂surface Ω| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, ∑ j, |∫ y, g i j y ∂surface Ω| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (2 * (ε * B / 2) * N) * ((2 : ℝ) ^ d * P / R) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).2
    _ = _ := by simp; ring

end BoundaryLayers
