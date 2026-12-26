/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Energy
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space

/-! Scalar energy inequalities for the example.
The lifted energy is in AKMP L819–829 and SZ17 L565–605. -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers

private theorem kinkGradMem {d : ℕ} {n : Point d} {v : LiftFunction d 1}
    (hv : LiftClass n v) : MemLp (Kink.grad n v) 2 (cylinderMeasure d) := by
  apply MemLp.of_eval_piLp
  intro i
  exact (TailAux.gradMem hv).eval_piLp (i, 0)

private theorem boundedWeightMem {d : ℕ} {f : Point d × ℝ → Point d}
    (hf : MemLp f 2 (cylinderMeasure d)) {b : Point d × ℝ → ℝ}
    (hb : Continuous b) {B : ℝ} (hB : ∀ z, |b z| ≤ B) :
    MemLp (fun z => b z • f z) 2 (cylinderMeasure d) := by
  refine (hf.norm.const_smul B).mono
    (hb.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)).trans (le_abs_self _)

private theorem innerIntegral {d : ℕ} {f g : Point d × ℝ → Point d}
    (hf : MemLp f 2 (cylinderMeasure d)) (hg : MemLp g 2 (cylinderMeasure d)) :
    Integrable (fun z => inner ℝ (f z) (g z)) (cylinderMeasure d) ∧
      (∫ z, inner ℝ (f z) (g z) ∂cylinderMeasure d) =
        inner ℝ (hf.toLp f) (hg.toLp g) := by
  have he : (fun z => inner ℝ (hf.toLp f z) (hg.toLp g z)) =ᵐ[cylinderMeasure d]
      fun z => inner ℝ (f z) (g z) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hw
    rw [hz, hw]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he,
    (integral_congr_ae he).symm.trans (L2.inner_def _ _).symm⟩

private theorem innerIntegralSq {d : ℕ} {f g : Point d × ℝ → Point d}
    (hf : MemLp f 2 (cylinderMeasure d)) (hg : MemLp g 2 (cylinderMeasure d)) :
    (∫ z, inner ℝ (f z) (g z) ∂cylinderMeasure d) ^ 2 ≤
      (∫ z, inner ℝ (f z) (f z) ∂cylinderMeasure d) *
      (∫ z, inner ℝ (g z) (g z) ∂cylinderMeasure d) := by
  rw [(innerIntegral hf hg).2, (innerIntegral hf hf).2, (innerIntegral hg hg).2,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  rw [← sq_abs (inner ℝ (hf.toLp f) (hg.toLp g))]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
    (abs_real_inner_le_norm _ _)

public theorem KinkEnergyAlgebra.proof : KinkEnergyAlgebra.Stmt := by
  intro d a l M ha hl hb n v w hv hw
  let b : Point d × ℝ → ℝ := fun z => Real.sqrt (a (z.1 - z.2 • n))
  have hb0 (z : Point d × ℝ) : 0 ≤ a (z.1 - z.2 • n) := hl.trans (hb _).1
  have hc : Continuous b := Real.continuous_sqrt.comp (ha.comp (by fun_prop))
  have hB (z : Point d × ℝ) : |b z| ≤ Real.sqrt M := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hb _).2
  have hmem (u : LiftFunction d 1) (hu : LiftClass n u) :
      MemLp (fun z => b z • Kink.grad n u z) 2 (cylinderMeasure d) :=
    boundedWeightMem (kinkGradMem hu) hc hB
  have he (u q : LiftFunction d 1) (z : Point d × ℝ) :
      inner ℝ (b z • Kink.grad n u z) (b z • Kink.grad n q z) =
        a (z.1 - z.2 • n) * inner ℝ (Kink.grad n u z) (Kink.grad n q z) := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      show b z ^ 2 = a (z.1 - z.2 • n) from Real.sq_sqrt (hb0 z)]
  have hi (u q : LiftFunction d 1) (hu : LiftClass n u) (hq : LiftClass n q) :
      Integrable (fun z => a (z.1 - z.2 • n) *
        inner ℝ (Kink.grad n u z) (Kink.grad n q z)) (cylinderMeasure d) :=
    ((innerIntegral (hmem u hu) (hmem q hq)).1).congr (ae_of_all _ (he u q))
  have hunit := (innerIntegral (kinkGradMem hv) (kinkGradMem hv)).1
  have hdiag := hi v v hv hv
  refine ⟨hi v w hv hw, ?_, ?_, ?_, ?_⟩
  · exact integral_nonneg fun z => mul_nonneg (hb0 z) real_inner_self_nonneg
  · simp only [Kink.pairing, one_mul, ← integral_const_mul]
    exact integral_mono (hunit.const_mul l) hdiag fun z =>
      mul_le_mul_of_nonneg_right (hb _).1 real_inner_self_nonneg
  · simpa only [he, Kink.pairing] using innerIntegralSq (hmem v hv) (hmem w hw)
  · simp only [Kink.pairing, one_mul, ← integral_const_mul]
    exact integral_mono hdiag (hunit.const_mul M) fun z =>
      mul_le_mul_of_nonneg_right (hb _).2 real_inner_self_nonneg

public theorem KinkEnergyPerturbation.proof : KinkEnergyPerturbation.Stmt := by
  intro d a η ha hb n v w hv hw
  let b : Point d × ℝ → ℝ := fun z => a (z.1 - z.2 • n) - 1
  have hc : Continuous b := (ha.comp (by fun_prop)).sub continuous_const
  have hη (z : Point d × ℝ) : |b z| ≤ η := hb _
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hb 0)
  have hV := kinkGradMem hv
  have hW := kinkGradMem hw
  have hBV := boundedWeightMem hV hc hη
  have hdiff :
      Kink.pairing a n v w - Kink.pairing (fun _ => 1) n w v =
        ∫ z, inner ℝ (b z • Kink.grad n v z) (Kink.grad n w z) ∂cylinderMeasure d := by
    have he (z : Point d × ℝ) :
        a (z.1 - z.2 • n) * inner ℝ (Kink.grad n v z) (Kink.grad n w z) =
          inner ℝ (b z • Kink.grad n v z) (Kink.grad n w z) +
            inner ℝ (Kink.grad n w z) (Kink.grad n v z) := by
      rw [real_inner_smul_left, real_inner_comm (Kink.grad n w z)]
      dsimp [b]
      ring
    simp only [Kink.pairing, one_mul, he]
    rw [integral_add (innerIntegral hBV hW).1 (innerIntegral hW hV).1]
    ring
  have hdiag :
      (∫ z, inner ℝ (b z • Kink.grad n v z) (b z • Kink.grad n v z)
        ∂cylinderMeasure d) ≤ η ^ 2 * Kink.pairing (fun _ => 1) n v v := by
    simp only [Kink.pairing, one_mul, ← integral_const_mul]
    refine integral_mono (innerIntegral hBV hBV).1
      ((innerIntegral hV hV).1.const_mul (η ^ 2)) fun z => ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
    apply mul_le_mul_of_nonneg_right _ real_inner_self_nonneg
    rw [← sq_abs (b z)]
    exact (sq_le_sq₀ (abs_nonneg _) hη0).2 (hη z)
  have hWdiag : 0 ≤ Kink.pairing (fun _ => 1) n w w := by
    simp only [Kink.pairing, one_mul]
    exact integral_nonneg fun _ => real_inner_self_nonneg
  rw [hdiff]
  refine (innerIntegralSq hBV hW).trans ?_
  simpa only [Kink.pairing, one_mul] using mul_le_mul_of_nonneg_right hdiag hWdiag

end BoundaryLayers
