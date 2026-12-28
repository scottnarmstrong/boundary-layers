/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Series.Poles
public import BoundaryLayers.Proofs.Regularity.Series.Interpolation
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Ordinary interpolation at a uniform distance from the poles for the series of cones. -/

open Set Metric Filter
open scoped ContDiff Topology

namespace BoundaryLayers.Series

@[expose] public noncomputable def away (D : ℕ) (K d : ℝ) : Set (Point (D + 1)) :=
  {x | x ∈ shell (D + 1) ∧ ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ K →
    d < ‖‖x‖⁻¹ • x - direction k‖}

private theorem ball_subset_away {D : ℕ} {K d ρ : ℝ} {x : Point (D + 1)}
    (hx : ‖x‖ = 1) (hρ : ρ ≤ 1 / 2) (hδ : ∀ k, PrimitiveVector k → ‖lattice k‖ ≤ K →
      d + 2 * ρ ≤ ‖x - direction k‖) : ball x ρ ⊆ away D K d := by
  intro y hy
  have hy' : ‖y - x‖ < ρ := by simpa only [mem_ball, dist_eq_norm] using hy
  have hy₁ : 1 / 2 < ‖y‖ := by
    have hn := norm_le_norm_sub_add x y
    rw [hx, norm_sub_rev] at hn
    linarith
  have hy₂ : ‖y‖ < 2 := by
    have hn := norm_le_norm_sub_add y x
    rw [hx] at hn
    linarith
  have hyn : y ≠ 0 := by
    intro h
    norm_num [h] at hy₁
  have hh := norm_normalized_sub_le hx hyn
  refine ⟨⟨hy₁, hy₂⟩, fun k hk hkK => ?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub x (‖y‖⁻¹ • y) (direction k)
  rw [norm_sub_rev x (‖y‖⁻¹ • y)] at htri
  linarith [hδ k hk hkK]

/-- A unit point away from the poles has rapid derivative bounds in ambient coordinates. -/
public theorem interpolate_ordinary_unit (D : ℕ) (p : ℕ → ℕ) (a j N : ℕ) :
    ∃ m : ℕ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (K A : ℝ) (f : Point (D + 1) → V), 2 ≤ K →
      PowerBound (away D K (K ^ a)⁻¹) K p f →
      (∀ x ∈ shell (D + 1), ‖f x‖ ≤ A * (K ^ m)⁻¹) →
      ∀ x, ‖x‖ = 1 → (∀ k, PrimitiveVector k → ‖lattice k‖ ≤ K →
        2 * (K ^ a)⁻¹ ≤ ‖x - direction k‖) →
      ‖iteratedFDeriv ℝ j f x‖ ≤ max 1 A * (K ^ N)⁻¹ := by
  obtain ⟨m, hm⟩ := interpolate p (a + 2) (D + 1) j N
  refine ⟨m, ?_⟩
  intro V _ _ K A f hK hf hsup x hx hs
  have hKpos : 0 < K := by linarith
  let ρ := (K ^ (a + 2))⁻¹
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ K ^ (a + 2) := hK.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K) (by omega : 1 ≤ a + 2))
    simpa only [one_div] using (inv_le_inv₀ (pow_pos hKpos _) (by norm_num : (0 : ℝ) < 2)).2 h
  have hρa : 2 * ρ ≤ (K ^ a)⁻¹ := by
    have h : (2 : ℝ) ≤ K ^ 2 := by nlinarith
    have hi : (K ^ 2)⁻¹ ≤ 1 / 2 := by
      simpa only [one_div] using (inv_le_inv₀ (pow_pos hKpos _) (by norm_num : (0 : ℝ) < 2)).2 h
    dsimp only [ρ]
    rw [pow_add, mul_inv]
    calc
      _ = (K ^ a)⁻¹ * (2 * (K ^ 2)⁻¹) := by ring
      _ ≤ (K ^ a)⁻¹ * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have hsub := ball_subset_away hx hρ fun k hk hkK => by linarith [hs k hk hkK]
  exact hm (Point (D + 1)) V (by simp [Point]) K A (ball x ρ) x f hK isOpen_ball
    (convex_ball _ _) Subset.rfl isBounded_ball
    ((diam_ball hρ0.le).trans (by linarith))
    ⟨hf.1.mono hsub, fun i y hy => hf.2 i y (hsub hy)⟩
    (fun y hy => hsup y (hsub hy).1) x (mem_ball_self hρ0)

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Radial homogeneity transports derivative bounds from the sphere to the shell. -/
public theorem shell_derivative_le {f : Point D → V}
    (hf : ∀ x, x ≠ 0 → f x = f (‖x‖⁻¹ • x)) {x : Point D} (hx : x ∈ shell D)
    (hfd : ContDiffAt ℝ ∞ f (‖x‖⁻¹ • x)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ 2 ^ j * ‖iteratedFDeriv ℝ j f (‖x‖⁻¹ • x)‖ := by
  have hpos : 0 < ‖x‖ := by have := hx.1; linarith
  let L : Point D →L[ℝ] Point D := ‖x‖⁻¹ • ContinuousLinearMap.id ℝ _
  have hL (y : Point D) : L y = ‖x‖⁻¹ • y := rfl
  have he : f =ᶠ[𝓝 x] f ∘ L := by
    refine Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds (show x ∈ {0}ᶜ from
      (norm_pos_iff.mp hpos))) fun y hy => ?_
    have hyn : y ≠ 0 := hy
    have hLy : L y ≠ 0 := by simp [hL, hpos.ne', hyn]
    change f y = f (L y)
    rw [hf y hyn, hf (L y) hLy, hL, norm_smul, norm_inv, norm_norm,
      mul_inv, smul_smul, inv_inv]
    congr 1
    field_simp [hpos.ne']
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  obtain ⟨s, hs, hfs⟩ := hfd.contDiffOn hj (by simp)
  obtain ⟨O, hOs, hO, hxO⟩ := _root_.mem_nhds_iff.mp hs
  have hOL : IsOpen (L ⁻¹' O) := hO.preimage L.continuous
  have hv := L.iteratedFDerivWithin_comp_right (hfs.mono hOs) hO.uniqueDiffOn hOL.uniqueDiffOn
    (show L x ∈ O from hxO) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hOL hxO, iteratedFDerivWithin_of_isOpen j hO (show L x ∈ O from hxO)] at hv
  rw [((he.iteratedFDeriv ℝ j).eq_of_nhds), hv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin, mul_comm]
  have hL2 : ‖L‖ ≤ 2 := by
    rw [show ‖L‖ = ‖‖x‖⁻¹ • (ContinuousLinearMap.id ℝ (Point D))‖ from rfl,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      _ ≤ ‖x‖⁻¹ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ 2 := by
        rw [mul_one, inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
        simpa only [one_div] using hx.1.le
  rw [hL]
  gcongr

end BoundaryLayers.Series
