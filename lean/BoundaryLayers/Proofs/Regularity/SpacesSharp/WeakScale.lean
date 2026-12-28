/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SpacesSharp.Differences
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Weak derivative testing after dilation. -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace BoundaryLayers.SpacesSharp

variable {D : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem integral_pair_diff {f : Point D → V} (hf : LocallyIntegrable f volume)
    {ψ : Point D → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (s : Point D) :
    (∫ y, ψ y • (f (y + s) - f y)) = ∫ y, (ψ (y - s) - ψ y) • f y := by
  have hshift : Integrable (fun y => ψ (y - s) • f y) :=
    hf.integrable_smul_left_of_hasCompactSupport (hψ.comp (continuous_id.sub continuous_const))
      (hc.comp_homeomorph (Homeomorph.addRight (-s)))
  have hbase := hf.integrable_smul_left_of_hasCompactSupport hψ hc
  have hplus : Integrable (fun y => ψ y • f (y + s)) := by
    simpa only [add_sub_cancel_right] using hshift.comp_add_right s
  simp_rw [smul_sub, sub_smul]
  rw [integral_sub hplus hbase, integral_sub hshift hbase, ←
    integral_add_right_eq_self (fun y => ψ (y - s) • f y) s]
  simp only [add_sub_cancel_right]

omit [CompleteSpace V] in
theorem weak_pair_diff {k : ℕ} {F : Point D → V} {G : Point D → Point D [×k]→L[ℝ] V}
    (hG : WeakDeriv k F G) {ψ : Point D → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (v : Fin k → Point D) (s : Point D) :
    (∫ y, iteratedFDeriv ℝ k ψ y v • (F (y + s) - F y)) =
      (-1 : ℝ) ^ k • ∫ y, ψ y • (G (y + s) v - G y v) := by
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Point D) ℝ v
  let d := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Point D) V v
  have hc₁ : HasCompactSupport (fun y => iteratedFDeriv ℝ k ψ y v) :=
    (hc.iteratedFDeriv k).comp_left (map_zero e)
  have hψ₁ : Continuous (fun y => iteratedFDeriv ℝ k ψ y v) :=
    e.continuous.comp (hψ.continuous_iteratedFDeriv (by simp))
  have hG₁ : LocallyIntegrable (fun y => G y v) volume := by
    apply (hG.2.1.smul ‖d‖).mono (d.continuous.comp_aestronglyMeasurable hG.2.1.aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      simpa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg d)] using d.le_opNorm (G y)
  rw [integral_pair_diff hG.1 hψ₁ hc₁, integral_pair_diff hG₁ hψ.continuous hc]
  have hφ : ContDiff ℝ ∞ (fun y => ψ (y - s) - ψ y) :=
    (hψ.comp (contDiff_id.sub contDiff_const)).sub hψ
  have hφc : HasCompactSupport (fun y => ψ (y - s) - ψ y) :=
    (hc.comp_homeomorph (Homeomorph.addRight (-s))).sub hc
  convert hG.2.2 _ hφ hφc v using 2
  congr with y
  have hshift : ContDiffAt ℝ k (fun w => ψ (w - s)) y :=
    ((hψ.comp (contDiff_id.sub contDiff_const)).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt
  rw [fun_iteratedFDeriv_sub_apply hshift
    ((hψ.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt), iteratedFDeriv_comp_sub,
    sub_apply]

/-- The translated and dilated scalar test centered at `x`. -/
@[expose] noncomputable def scaledTest (φ : Point D → ℝ) (x : Point D) (r : ℝ) : Point D → ℝ :=
  fun y => φ (r⁻¹ • (y - x))

omit [CompleteSpace V] in
theorem weak_blowup_pair_diff {k : ℕ} {F : Point D → V} {G : Point D → Point D [×k]→L[ℝ] V}
    (hG : WeakDeriv k F G) {φ : Point D → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Fin k → Point D) (x h : Point D) {r : ℝ} (hr : 0 < r) :
    (∫ z, iteratedFDeriv ℝ k φ z v • (blowup F x r (z + h) - blowup F x r z)) =
      ((-1 : ℝ) ^ k * r⁻¹ * (r ^ D)⁻¹ * r ^ k) •
        ∫ y, scaledTest φ x r y • (G (y + r • h) v - G y v) := by
  let L : Point D →L[ℝ] Point D := r⁻¹ • ContinuousLinearMap.id ℝ (Point D)
  let ψ := scaledTest φ x r
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hcψ : HasCompactSupport ψ :=
    (hc.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).comp_homeomorph
      (Homeomorph.addRight (-x))
  have hd (y : Point D) : iteratedFDeriv ℝ k ψ y v =
      (r⁻¹) ^ k * iteratedFDeriv ℝ k φ (r⁻¹ • (y - x)) v := by
    change iteratedFDeriv ℝ k (fun y => (φ ∘ L) (y - x)) y v = _
    rw [iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hφ _ (by simp)]
    change iteratedFDeriv ℝ k φ (r⁻¹ • (y - x)) (fun i => r⁻¹ • v i) = _
    rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have he (z : Point D) : r⁻¹ • ((x + r • z) - x) = z := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have htest (z : Point D) : iteratedFDeriv ℝ k φ z v =
      r ^ k * iteratedFDeriv ℝ k ψ (x + r • z) v := by
    rw [hd, he, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  let A (y : Point D) := iteratedFDeriv ℝ k ψ y v • (F (y + r • h) - F y)
  have hA : (∫ z, A (x + r • z)) = (r ^ D)⁻¹ • ∫ y, A y := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => A (x + y)) r (hR := hr.le),
      finrank_euclideanSpace_fin, integral_add_left_eq_self]
  have hfun (z : Point D) :
      iteratedFDeriv ℝ k φ z v • (blowup F x r (z + h) - blowup F x r z) =
        (r⁻¹ * r ^ k) • A (x + r • z) := by
    rw [htest, blowup, blowup, ← smul_sub, sub_sub_sub_cancel_right, smul_add, ← add_assoc,
      smul_smul, mul_comm (r ^ k * _) _, ← mul_assoc]
    simp only [A, smul_smul]
  simp_rw [hfun]
  rw [integral_smul, hA, show (∫ y, A y) =
      (-1 : ℝ) ^ k • ∫ y, ψ y • (G (y + r • h) v - G y v) from weak_pair_diff hG hψ hcψ v (r • h)]
  simp only [smul_smul]
  congr 1
  ring

end BoundaryLayers.SpacesSharp
