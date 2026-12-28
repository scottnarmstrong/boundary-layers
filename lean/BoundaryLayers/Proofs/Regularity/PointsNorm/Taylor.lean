/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Kernel
public import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
import all BoundaryLayers.Proofs.Regularity.LocalForm.ChartMean
import all BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
import BoundaryLayers.Proofs.Regularity.Points.Means
import BoundaryLayers.Proofs.Regularity.KernelExpansion.Taylor

/-! Taylor bounds for phase pairings. -/

open Set MeasureTheory
open scoped ContDiff Nat

noncomputable section

namespace BoundaryLayers.PointsNorm

variable {D d : ℕ} {ι : Type} [Fintype ι]

/-- Bound the derivative of the phase pairing with a fixed smooth multiplier. -/
public theorem pairing_deriv_bound {U T : Set (Point D)} {I : Set ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hT : IsCompact T) (hTU : T ⊆ U)
    {ψ : Point D → Point d} (hψ : ContDiffOn ℝ ∞ ψ U)
    {g : BoundaryInput d ι} (hg : SmoothDatum g)
    {Y : ℝ → Point D} (hY : ContDiffOn ℝ ∞ Y I) (hYT : MapsTo Y I T)
    {M : Point d → Vec (ι × ι)} (hM : ContDiff ℝ ∞ M)
    {a B t : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B) (ht : t ∈ I) (j : ℕ)
    (haM : ∀ y, ‖M y‖ ≤ a)
    (hBY : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i Y t‖ ≤ B ^ i) :
    ‖iteratedDeriv j (fun r => average fun y => LocalForm.matrixContract (M y) (g (ψ (Y r), y))) t‖ ≤
      ((2 : ℝ) ^ j * a * j.factorial * B ^ j) * chartNorm ψ T g j := by
  let F := fun r => average fun y => LocalForm.matrixContract (M y) (g (ψ (Y r), y))
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × Point d => M p.2) (I ×ˢ univ) :=
    (hM.comp contDiff_snd).contDiffOn
  have hh := LocalForm.chart_mean_bound hU hI hT hTU hψ hg hY (hYT.mono_right hTU) hs ht
    (hYT ht) ha hB (fun i hi y => ?_) hBY
  · change ‖iteratedDeriv j F t‖ ≤ _
    rw [iteratedDeriv_eq_iteratedFDeriv]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_one, one_pow, mul_one]
    exact hh
  · by_cases hi₀ : i = 0
    · subst i
      simpa only [norm_iteratedFDeriv_zero] using haM y
    · simpa [iteratedFDeriv_const_of_ne hi₀] using ha

/-- The Taylor polynomial uses the same coefficients for every order. -/
public theorem pairing_taylor {U T : Set (Point D)} {I : Set ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hT : IsCompact T) (hTU : T ⊆ U)
    {ψ : Point D → Point d} (hψ : ContDiffOn ℝ ∞ ψ U)
    {g : BoundaryInput d ι} (hg : SmoothDatum g)
    {Y : ℝ → Point D} (hY : ContDiffOn ℝ ∞ Y I) (hYT : MapsTo Y I T)
    {M : Point d → Vec (ι × ι)} (hM : ContDiff ℝ ∞ M)
    {a B r : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B) (hr : 0 < r) (hrI : Icc 0 r ⊆ I) (l : ℕ)
    (haM : ∀ y, ‖M y‖ ≤ a)
    (hBY : ∀ t ∈ Icc 0 r, ∀ i, 1 ≤ i → i ≤ l + 1 → ‖iteratedFDeriv ℝ i Y t‖ ≤ B ^ i) :
    let F := fun t => average fun y => LocalForm.matrixContract (M y) (g (ψ (Y t), y))
    ‖F r - ∑ i ∈ Finset.range (l + 1), r ^ i • ((i ! : ℝ)⁻¹ • iteratedDeriv i F 0)‖ ≤
      (((2 : ℝ) ^ (l + 1) * a * (l + 1).factorial * B ^ (l + 1)) * chartNorm ψ T g (l + 1)) *
        r ^ (l + 1) := by
  dsimp only
  let F := fun t => average fun y => LocalForm.matrixContract (M y) (g (ψ (Y t), y))
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × Point d => M p.2) (I ×ˢ univ) :=
    (hM.comp contDiff_snd).contDiffOn
  have hF : ContDiffOn ℝ ∞ F I :=
    (LocalForm.chart_mean_jet hU hI hψ hg hY (hYT.mono_right hTU) hs).1
  have hh := KernelExpansion.taylor_interval hI hF (a := 0) (T := r) hr
    (by rwa [zero_add]) l (fun t ht => pairing_deriv_bound hU hI hT hTU hψ hg hY hYT
      hM ha hB (hrI (by simpa only [zero_add] using ht)) (l + 1) haM
      (hBY t (by simpa only [zero_add] using ht)))
  rw [zero_add] at hh
  change ‖F r - _‖ ≤ _
  have he : (∑ i ∈ Finset.range (l + 1), r ^ i • ((i ! : ℝ)⁻¹ • iteratedDeriv i F 0)) =
      ∑ i ∈ Finset.range (l + 1), ((i ! : ℝ)⁻¹ * r ^ i) • iteratedDeriv i F 0 :=
    Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  change ‖F r - (∑ i ∈ Finset.range (l + 1), r ^ i • ((i ! : ℝ)⁻¹ • iteratedDeriv i F 0))‖ ≤ _
  rwa [he]

/-- Control the phase pairing by the zeroth term of the chart norm. -/
public theorem pairing_norm_bound {U T : Set (Point D)}
    (hU : IsOpen U) (hT : IsCompact T) (hTU : T ⊆ U)
    {ψ : Point D → Point d} (hψ : ContDiffOn ℝ ∞ ψ U)
    {g : BoundaryInput d ι} (hg : SmoothDatum g)
    {M : Point d → Vec (ι × ι)} (hM : Continuous M) {a : ℝ} (ha : 0 ≤ a)
    (haM : ∀ y, ‖M y‖ ≤ a) {x : Point D} (hx : x ∈ T) (j : ℕ) :
    ‖average (fun y => LocalForm.matrixContract (M y) (g (ψ x, y)))‖ ≤
      a * chartNorm ψ T g j := by
  have hgx : Continuous (fun y => g (ψ x, y)) :=
    hg.1.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 := LocalForm.integral_phase_le_l2
    (fun S => hgx.norm.continuousOn (s := S)) (fun _ => norm_nonneg _)
  have h2 : √(∫ y, ‖g (ψ x,y)‖ ^ 2 ∂torus d) ≤ chartNorm ψ T g j := by
    refine le_trans ?_ (le_ciSup (LocalForm.chart_jet_majorant hU hψ hg hT hTU j) ⟨x,hx⟩)
    have h := Finset.single_le_sum
      (f := fun i => √(∫ y, ‖iteratedFDeriv ℝ i (fun z => g (ψ z, y)) x‖ ^ 2 ∂torus d))
      (fun i _ => Real.sqrt_nonneg _) (show 0 ∈ Finset.range (j + 1) by simp)
    simpa only [norm_iteratedFDeriv_zero] using h
  have hgint := PointExpansion.phase_integrable hgx.norm
  have hMint := PointExpansion.phase_integrable ((LocalForm.matrixContract.continuous.comp hM).clm_apply hgx).norm
  calc
    _ ≤ ∫ y, ‖LocalForm.matrixContract (M y) (g (ψ x,y))‖ ∂torus d := norm_integral_le_integral_norm _
    _ ≤ ∫ y, a * ‖g (ψ x,y)‖ ∂torus d := integral_mono hMint (hgint.const_mul a)
      (fun y => (LocalForm.matrix_contract_bound _ _).trans
        (mul_le_mul_of_nonneg_right (haM y) (norm_nonneg _)))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) ha

end BoundaryLayers.PointsNorm
