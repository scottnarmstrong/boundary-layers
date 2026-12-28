/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase
import BoundaryLayers.Proofs.Regularity.Theorems
import all BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannWeak
import BoundaryLayers.Proofs.Regularity.LaminateCells.Pole

/-! Weak tangential data and boundedness away from the pole. -/

open MeasureTheory
open scoped NNReal ENNReal

namespace BoundaryLayers.LaminateWeak

theorem entries_regular {D : ℕ} (hD : 1 ≤ D) {Ω : Domain (D + 1)}
    {ell : ℝ} {A : Coeff (D + 1) 1} {χ χstar H g gbar v}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hdata : NeumannData Ω A H χstar g gbar)
    (hv : ContinuousDatum Ω gbar v) :
    (∃ K : ℝ≥0, LipschitzOnWith K v (boundary Ω)) ∧
    (∀ᵐ x ∂surface Ω, DifferentiableWithinAt ℝ v (boundary Ω) x) := by
  have hd : 2 ≤ D + 1 := by omega
  obtain ⟨r, hr⟩ := Lipschitz.Neumann.proof (D + 1) hd
  obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof A r hs
  obtain ⟨B, _, hB⟩ := hr 1 one_pos Ω ell M
  obtain ⟨_, _, w, hwae, _, hwLip⟩ := hB A g χ χstar H gbar he hs hM hg hc hdata
  let C : ℝ≥0 := Real.toNNReal (B * rmsC1 Ω g)
  have hwL : LipschitzOnWith C w (boundary Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm]
      exact (hwLip x hx y hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hEq := (RegCharts.proof D Ω hD).2.2 _ gbar v w hv ⟨hwL.continuousOn, hwae⟩
  have hvL : LipschitzOnWith C v (boundary Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [hEq hx, hEq hy]
      exact hwL.dist_le_mul x hx y hy
  obtain ⟨u, hu, hdiff⟩ := (Regularity.Differentiable.proof D 1 hD one_pos).2
    Ω ell A g χ χstar H gbar he hs hg hc hdata
  have huv := (RegCharts.proof D Ω hD).2.2 _ gbar v u hv hu
  have hvae : ∀ᵐ x ∂surface Ω, DifferentiableWithinAt ℝ v (boundary Ω) x := by
    filter_upwards [BdryError.boundaryAE Ω, hdata.2.1] with x hx hDio
    exact (hdiff x hx (DenseKinks.diophantine_not_rational hDio)).congr huv (huv hx)
  exact ⟨⟨C, hvL⟩, hvae⟩

theorem weak_estimate_away {d : ℕ} (hd : 2 ≤ d) {Ω : Domain d}
    (hball : Ω.interior = Metric.ball 0 1)
    {h : Field d 1} (hh : MemLp h ⊤ (surface Ω)) (q : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ᵐ x ∂surface Ω, 0 < x ⟨0, by omega⟩ → δ ≤ axisDistance hd x →
      |h x 0 + q * (x ⟨1, by omega⟩ / axisDistance hd x)| ≤ C * axisDistance hd x := by
  let M := (eLpNorm h ⊤ (surface Ω)).toReal
  have hM : ∀ᵐ x ∂surface Ω, ‖h x‖ ≤ M := by
    filter_upwards [enorm_ae_le_eLpNormEssSup h (surface Ω)] with x hx
    rw [← eLpNorm_exponent_top hh.aestronglyMeasurable] at hx
    simpa [M] using ENNReal.toReal_mono hh.eLpNorm_ne_top hx
  refine ⟨(M + |q|) / δ, ?_⟩
  filter_upwards [BdryError.boundaryAE Ω, hM] with x hx hxM hx₀ hr
  have hr₀ : 0 < axisDistance hd x := hδ.trans_le hr
  obtain ⟨_, _, _, hpolar⟩ := LaminateCells.hemisphere_polar hd hball hx hx₀
  obtain ⟨w, hw, _, hwcoord, _⟩ := hpolar hr₀
  have hcoord : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ :=
    Fin.ne_of_val_ne (by change 1 ≠ 0; decide)
  have hw₁ : |w ⟨1, by omega⟩| ≤ 1 := by
    rw [← hw, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le w _
  have hxq : |x ⟨1, by omega⟩ / axisDistance hd x| ≤ 1 := by
    rw [hwcoord _ hcoord, mul_comm, mul_div_cancel_right₀ _ hr₀.ne']
    exact hw₁
  have hnorm : |h x 0| ≤ M :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (h x) 0 :
      |h x 0| ≤ ‖h x‖).trans hxM
  calc
    _ ≤ |h x 0| + |q * (x ⟨1, by omega⟩ / axisDistance hd x)| := abs_add_le _ _
    _ ≤ M + |q| := by
      rw [abs_mul]
      exact add_le_add hnorm (mul_le_of_le_one_right (abs_nonneg _) hxq)
    _ = (M + |q|) / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (div_nonneg (by linarith [abs_nonneg (h x 0), abs_nonneg q]) hδ.le)

end BoundaryLayers.LaminateWeak
