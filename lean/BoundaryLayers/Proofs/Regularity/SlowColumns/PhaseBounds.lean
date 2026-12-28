/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Parameter
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import Mathlib.Analysis.Calculus.MeanValue

/-! Separation and uniform finite sums for the slow flux rows. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open Set ContinuousLinearMap RegLayer
open scoped ContDiff

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

public theorem pb_sum_card {ι : Type} [Fintype ι] {S : Set E} {K : ℝ} (hK : 0 ≤ K)
    (hcard : (Fintype.card ι : ℝ) ≤ K) (hS : IsOpen S) {e : ℕ → ℕ}
    (f : ι → E → A) (hf : ∀ i, PowerBound S K e (f i)) :
    PowerBound S K (fun j => e j + 1) (fun x => ∑ i, f i x) := by
  classical
  refine ⟨ContDiffOn.sum fun i _ => (hf i).1, fun n x hx => ?_⟩
  have hi (i : ι) : ContDiffAt ℝ ∞ (f i) x := (hf i).1.contDiffAt (hS.mem_nhds hx)
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hi i).of_le (by simp))]
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ n (f i) x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, K ^ e n := Finset.sum_le_sum fun i _ => (hf i).2 n x hx
    _ ≤ K ^ (e n + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
      rw [mul_comm (K ^ e n) K]
      exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hK _)

public theorem radial_difference {K : ℝ} {e : ℕ → ℕ} {Θ : Set E}
    {f : ℝ × E → ℝ} (hK : 0 < K) (hΘ : IsOpen Θ)
    (hf : PowerBound (strip K (e 0) Θ) K e f)
    (x : ℝ × E) (hx : x ∈ strip K (e 0) Θ) :
    |f x - f (0, x.2)| ≤ K ^ e 1 * |x.1| := by
  let I := Ioo (-(K ^ e 0)⁻¹) (K ^ e 0)⁻¹ ×ˢ {x.2}
  have hI : Convex ℝ I := (convex_Ioo _ _).prod (convex_singleton _)
  have hsub : I ⊆ strip K (e 0) Θ := fun z hz => ⟨hz.1, by
    have he : z.2 = x.2 := hz.2
    rw [he]
    exact hx.2⟩
  have hD (z : ℝ × E) (hz : z ∈ I) : DifferentiableAt ℝ f z :=
    ((hf.1.contDiffAt ((strip_open hΘ).mem_nhds (hsub hz))).differentiableAt (by simp))
  have hN (z : ℝ × E) (hz : z ∈ I) : ‖fderiv ℝ f z‖ ≤ K ^ e 1 := by
    rw [← norm_iteratedFDeriv_one]
    exact hf.2 1 z (hsub hz)
  have hh := hI.norm_image_sub_le_of_norm_fderiv_le hD hN
    (show (0, x.2) ∈ I from ⟨(pole_mem_strip hK hx.2).1, rfl⟩)
    (show x ∈ I from ⟨hx.1, rfl⟩)
  have he : ‖x - (0, x.2)‖ = |x.1| := by
    change max ‖x.1 - 0‖ ‖x.2 - x.2‖ = _
    rw [sub_zero, sub_self, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)]
  simpa only [he, Real.norm_eq_abs] using hh

public theorem phase_gap {K : ℝ} {e : ℕ → ℕ} {Θ : Set E}
    {a₁ a₂ : ℝ × E → ℝ} (hK : 2 ≤ K) (hΘ : IsOpen Θ)
    (h₁ : PowerBound (strip K (e 0) Θ) K e a₁) (h₂ : PowerBound (strip K (e 0) Θ) K e a₂)
    (hsep : ∀ θ ∈ Θ, K⁻¹ ≤ |a₁ (0, θ) - a₂ (0, θ)|)
    {b : ℕ} (hb₀ : e 0 ≤ b) (hb₁ : e 1 + 3 ≤ b) (x : ℝ × E) (hx : x ∈ strip K b Θ) :
    (K ^ 2)⁻¹ ≤ |a₁ x - a₂ x| := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hx₀ := strip_mono hK1 hb₀ Subset.rfl hx
  have hdiff₁ := radial_difference hK0 hΘ h₁ x hx₀
  have hdiff₂ := radial_difference hK0 hΘ h₂ x hx₀
  have ha : |x.1| ≤ (K ^ (e 1 + 3))⁻¹ :=
    (abs_lt.mpr hx.1).le.trans (inv_anti₀ (pow_pos hK0 _) (pow_le_pow_right₀ hK1 hb₁))
  have herr : K ^ e 1 * |x.1| ≤ (K ^ 3)⁻¹ := calc
    _ ≤ K ^ e 1 * (K ^ (e 1 + 3))⁻¹ := mul_le_mul_of_nonneg_left ha (pow_nonneg hK0.le _)
    _ = _ := by rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK0.ne'), one_mul]
  have htri : |a₁ (0, x.2) - a₂ (0, x.2)| ≤
      |a₁ x - a₂ x| + |a₁ x - a₁ (0, x.2)| + |a₂ x - a₂ (0, x.2)| := by
    have he : a₁ (0, x.2) - a₂ (0, x.2) =
        a₁ x - a₂ x + -(a₁ x - a₁ (0, x.2)) + (a₂ x - a₂ (0, x.2)) := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    simpa only [abs_neg] using abs_add_le (a₁ x - a₂ x) (-(a₁ x - a₁ (0, x.2)))
  have hnum : (K ^ 2)⁻¹ + 2 * (K ^ 3)⁻¹ ≤ K⁻¹ := by
    field_simp
    nlinarith
  linarith [hsep x.2 hx.2, hdiff₁.trans herr, hdiff₂.trans herr]

end BoundaryLayers.SlowColumns
