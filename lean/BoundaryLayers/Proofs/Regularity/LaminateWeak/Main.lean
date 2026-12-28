/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateWeak.Entries
import all BoundaryLayers.Proofs.Regularity.LaminateWeak.NearPole
import all BoundaryLayers.Proofs.Regularity.LaminateWeak.Model
import all BoundaryLayers.Proofs.Regularity.LaminateWeak.WeakDatum
import all BoundaryLayers.Proofs.Regularity.LaminateWeak.RotationWeak
import all BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannWeak
import BoundaryLayers.Proofs.Regularity.LaminateCells.Pole
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere

/-! The almost everywhere weak Neumann datum of the scalar laminate. -/

open MeasureTheory

noncomputable section

namespace BoundaryLayers.LaminateWeak

variable {D : ℕ} {Ω : Domain (D + 1)}

private theorem sum_model (hd : 2 ≤ D + 1) {x : Point (D + 1)}
    (hr : 0 < axisDistance hd x) (q : ℝ) :
    (∑ l, ∑ k, deriv (fun t => entryModel hd q (DenseKinks.sphereFlow l k t x) l k) 0) =
      -q * (x 0 * ((D + 1 : ℕ) - 1 : ℝ) * (x ⟨1, by omega⟩ / axisDistance hd x)) := by
  classical
  let j : Fin (D + 1) := ⟨1, by omega⟩
  have hj : j ≠ 0 := Fin.ne_of_val_ne (by change 1 ≠ 0; decide)
  rw [Finset.sum_eq_single (0 : Fin (D + 1))]
  · let f (k : Fin (D + 1)) := deriv (fun t =>
      entryModel hd q (DenseKinks.sphereFlow 0 k t x) 0 k) 0
    change (∑ k, f k) = -q * (x 0 * ((D + 1 : ℕ) - 1 : ℝ) * (x j / ‖transverse 0 x‖))
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), show f 0 = 0 by simp [f, entryModel],
      add_zero, ← model_rotation_sum hj (i := 0) (x := x) hr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.ne_of_mem_erase hk
    have hd' := model_rotation_derivative hj hkn (i := 0) (x := x) hr
    change f k = -q * _
    rw [hd'.deriv]
    simpa [f, entryModel, hkn, j, transverse_apply, axisDistance] using (hd'.const_mul (-q)).deriv
  · intro l _ hl
    simp [entryModel, hl]
  · simp

private theorem near_estimate (hd : 2 ≤ D + 1) (hball : Ω.interior = Metric.ball 0 1)
    {v : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)} {q M : ℝ}
    {x : Point (D + 1)} (hx : x ∈ boundary Ω) (hn : Diophantine (Ω.normal x))
    (hx₀ : 0 < x 0)
    (hder : ∀ l k,
      |deriv (fun t => v (DenseKinks.sphereFlow l k t x) (l, k, 0)) 0 -
        deriv (fun t => entryModel hd q (DenseKinks.sphereFlow l k t x) l k) 0| ≤
          M * axisDistance hd x) :
    |(∑ l, ∑ k, deriv (fun t => v (DenseKinks.sphereFlow l k t x) (l, k, 0)) 0) +
      q * ((D + 1 : ℕ) - 1 : ℝ) * (x ⟨1, by omega⟩ / axisDistance hd x)| ≤
        (((D + 1 : ℕ) : ℝ)^2 * M + |q * ((D + 1 : ℕ) - 1 : ℝ)|) * axisDistance hd x := by
  let r := axisDistance hd x
  let j : Fin (D + 1) := ⟨1, by omega⟩
  obtain ⟨hr₀, hr₁, hxzero, hpolar⟩ := LaminateCells.hemisphere_polar hd hball hx hx₀
  have hr : 0 < r := by
    refine lt_of_le_of_ne hr₀ fun hz => ?_
    have he := hxzero hz.symm
    apply DenseKinks.diophantine_not_rational hn
    exact ⟨_, LaminateCells.axis_primitive 0, by
      rw [(KinkBallNormal.proof Ω hd hball).2 x hx, he, LaminateCells.direction_axis]
      rfl⟩
  obtain ⟨w, hw, hw₀, hwcoord, hxp⟩ := hpolar hr
  have hj : j ≠ 0 := Fin.ne_of_val_ne (by change 1 ≠ 0; decide)
  have hratio : |x j / r| ≤ 1 := by
    rw [hwcoord _ hj, mul_comm, mul_div_cancel_right₀ _ hr.ne']
    simpa [Real.norm_eq_abs, hw] using PiLp.norm_apply_le w j
  have hxis : x 0 = √(1 - r ^ 2) := by
    have hw₀' : w 0 = 0 := hw₀
    conv_lhs => rw [hxp]
    simp [nearPoint, basis, hw₀', r]
  have hxle : x 0 ≤ 1 := by rw [hxis]; exact Real.sqrt_le_one.mpr (by nlinarith)
  have hxerr : |1 - x 0| ≤ r := by
    have hSq : (x 0)^2 + r^2 = 1 := by
      rw [hxis, Real.sq_sqrt (show 0 ≤ 1 - r ^ 2 by nlinarith [hr₁])]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr hxle)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxle) hx₀.le, mul_nonneg hr.le (sub_nonneg.mpr hr₁.le)]
  let S := ∑ l, ∑ k, deriv (fun t => v (DenseKinks.sphereFlow l k t x) (l, k, 0)) 0
  let S₀ := ∑ l, ∑ k, deriv (fun t => entryModel hd q (DenseKinks.sphereFlow l k t x) l k) 0
  have hS : |S - S₀| ≤ (((D + 1 : ℕ) : ℝ)^2 * M) * r := by
    simp only [S, S₀, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow (l : Fin (D + 1)) := (Finset.abs_sum_le_sum_abs
      (fun k : Fin (D + 1) => deriv (fun t => v (DenseKinks.sphereFlow l k t x) (l, k, 0)) 0 -
        deriv (fun t => entryModel hd q (DenseKinks.sphereFlow l k t x) l k) 0) Finset.univ).trans
      (Finset.sum_le_sum (fun k _ => hder l k))
    refine (Finset.sum_le_sum (fun l _ => hrow l)).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  have hmodel := sum_model hd hr q
  let c := q * ((D + 1 : ℕ) - 1 : ℝ)
  change |S + c * (x j / r)| ≤ _
  have heq : S + c * (x j / r) = S - S₀ + c * (1 - x 0) * (x j / r) := by
    rw [show S₀ = _ from hmodel]
    dsimp [c, j, r]
    ring
  rw [heq, add_mul]
  refine (abs_add_le _ _).trans (add_le_add hS ?_)
  rw [abs_mul, abs_mul]
  exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hratio)).trans
    (mul_le_mul_of_nonneg_left hxerr (abs_nonneg _))

end BoundaryLayers.LaminateWeak

namespace BoundaryLayers.Laminate.Neumann

open LaminateWeak

public theorem of_entries (h : EntriesStmt) : Laminate.Neumann.Stmt := by
  intro d hd η hη₀ hη
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  have hD : 1 ≤ D := by omega
  obtain ⟨hΩ, ⟨ell, he⟩, hs, hg, χ, χstar, H, hc, hdat⟩ := h (D + 1) hd η hη₀ hη
  refine ⟨hΩ, ⟨ell, he⟩, hs, hg, χ, χstar, H, hc, fun Ω hball => ?_⟩
  obtain ⟨gbar, v, hgbar, hv, C, hC⟩ := hdat Ω hball
  let q := η / (2 * √√(1 - η ^ 2))
  let c := q * ((D + 1 : ℕ) - 1 : ℝ)
  have hentry : ∀ x ∈ boundary Ω, 0 < x 0 → ∀ l k,
      |v x (l, k, 0) - entryModel hd q x l k| ≤ C * axisDistance hd x ^ 2 := by
    intro x hx hx₀ l k
    have hh := hC x hx hx₀ l k
    by_cases hlk : l = 0 ∧ k ≠ 0
    · simpa [entryModel, hlk, q, neg_mul, sub_neg_eq_add] using hh
    · simpa [entryModel, hlk] using hh
  obtain ⟨⟨K, hK⟩, hvd⟩ := entries_regular hD he hs hg hc hgbar hv
  let f : Field (D + 1) 1 := fun x => vec fun α =>
    ∑ l, ∑ k, deriv (fun t => v (DenseKinks.sphereFlow l k t x) (l, k, α)) 0
  have hf : WeakTangentialDatum Ω gbar f := rotation_weak_datum hd hball hK hv.2 hvd
  obtain ⟨δ, hδ, M, hM, hNear⟩ := near_pole_rotation hD hd hball he hs hg hc hgbar hv hentry
  obtain ⟨Caway, hAway⟩ := weak_estimate_away hd hball hf.1 c hδ
  let Cnear := (((D + 1 : ℕ) : ℝ)^2 * M + |c|)
  let Cfinal := max C (max Caway Cnear)
  have hcoeff : η * ((D + 1 : ℕ) - 1 : ℝ) / (2 * √√(1 - η ^ 2)) = c := by
    dsimp [c, q]
    ring
  refine ⟨gbar, v, f, hgbar, hv, hf, Cfinal, ?_, ?_⟩
  · intro x hx hx₀ l k
    exact (hC x hx hx₀ l k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · filter_upwards [BdryError.boundaryAE Ω, hgbar.2.1, hAway] with x hx hDio haway hx₀
    rw [hcoeff]
    by_cases hr : axisDistance hd x < δ
    · exact (near_estimate hd hball hx hDio hx₀ (hNear x hx hDio hx₀ hr)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right Caway Cnear).trans (le_max_right _ _)) (norm_nonneg _))
    · exact (haway hx₀ (le_of_not_gt hr)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left Caway Cnear).trans (le_max_right _ _)) (norm_nonneg _))

end BoundaryLayers.Laminate.Neumann
