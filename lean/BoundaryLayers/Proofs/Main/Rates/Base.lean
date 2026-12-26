/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Statements.Rate.Convergence
public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Data.Regularity
public import BoundaryLayers.Statements.Main.Combined

import BoundaryLayers.Proofs.Cell.Effective.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The rate theorems AKMP L254–278 and L289–301 and SZ16 L173–193 and L331–355, from the background
theorems named as hypotheses. The planar Neumann rate is proved in PROOF §6.4. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers.MainRates

variable {d m : ℕ}

private theorem effectiveElliptic {A : Coeff d m} {H : Tensor d m} {χ χstar : Corrector d m}
    (h : HasCells A χ χstar H) : ∃ ell, Elliptic ell (fun _ => H) := by
  obtain ⟨_, _, _, _, _, _, _, _, ell, _, he, _⟩ := h
  exact ⟨ell, he⟩

private theorem oscillatingSmooth {S : Set (Point d)} {A : Coeff d m} (hs : SmoothCoefficients A)
    (ε : ℝ) : SmoothCoeffNear S (oscillating A ε) := by
  intro i j α β
  exact ⟨univ, isOpen_univ, subset_univ _, ((hs.2 i j α β).comp
    (contDiff_id.const_smul ε⁻¹)).contDiffOn⟩

private theorem diagonalSmooth {ι : Type} [Fintype ι] {g : BoundaryInput d ι}
    (hs : SmoothDatum g) (ε : ℝ) : ContDiff ℝ ∞ (diagonalDatum g ε) :=
  hs.1.comp (contDiff_id.prodMk (contDiff_id.const_smul ε⁻¹))

private theorem boundedDirichletProblems
    (hD : RateClassicalDirichlet.Stmt) (hlim : RateBoundedDirichlet.Stmt)
    (hd : 2 ≤ d) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {ell : ℝ} {g : BoundaryInput d (Fin m)} {gbar : Field d m}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hgbar : DirichletData Ω A H χstar g gbar) :
    DirichletProblems Ω A H g gbar := by
  obtain ⟨ell₀, he₀⟩ := effectiveElliptic hc
  obtain ⟨_, _, hlimit⟩ := hlim Ω H ell₀ hd he₀
  refine ⟨(hlimit _ hgbar.1).1, ?_⟩
  intro ε _
  exact hD Ω (oscillating A ε) ell _ hd (by
    exact ⟨he.1, fun y => he.2 (ε⁻¹ • y)⟩)
    (oscillatingSmooth hs ε) ⟨univ, isOpen_univ, subset_univ _, (diagonalSmooth hg ε).contDiffOn⟩

private theorem centeredNeumannProblems
    (hN : RateClassicalNeumann.Stmt) (hlim : RateWeakNeumannSolve.Stmt)
    (hunique : RateWeakNeumannUnique.Stmt) (hload : RateCenteredLoads.Stmt)
    (hd : 2 ≤ d) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {ell : ℝ} {g₀ : BoundaryInput d (Fin m)}
    {g : BoundaryInput d (NeumannIndex d m)} {gbar : Point d → Vec (NeumannIndex d m)}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg₀ : SmoothDatum g₀) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hgb : MemLp gbar ⊤ (surface Ω))
    {B : ℝ} (hW : BoundaryWOneBound Ω 2 gbar B)
    (scales : Set ℝ) (hsc : scales ⊆ Ioi 0) :
    HasCenteringInputs Ω g₀ ∧
      NeumannProblems Ω A H g (centeredOscillatingLoad Ω g₀)
        (centeredAverageLoad Ω g₀) gbar scales := by
  obtain ⟨ell₀, he₀⟩ := effectiveElliptic hc
  obtain ⟨_, _, hloads⟩ := hload Ω hd
  obtain ⟨hInputs, hCompat, hBounded, _, hMicro⟩ := hloads g₀ g hg₀ hg
  let : IsFiniteMeasure (surface Ω) := ⟨hInputs.2.1⟩
  obtain ⟨u₀, hu₀⟩ := hlim Ω H ell₀ hd he₀ 0 _ gbar B (by simp)
    (hBounded.mono_exponent le_top) hCompat hW
  refine ⟨hInputs, hCompat.2.1, hgb, ⟨u₀, hu₀, ?_⟩, ?_⟩
  · intro v hv
    exact hunique Ω H ell₀ hd he₀ _ v u₀ _ hv hu₀
  · intro ε hε
    obtain ⟨_, _, _, hSmooth, hCompatε, hIntegrable, _⟩ := hMicro ε (hsc hε)
    exact ⟨hIntegrable, hN Ω (oscillating A ε) ell 0 _ hd
      ⟨he.1, fun y => he.2 (ε⁻¹ • y)⟩ (oscillatingSmooth hs ε)
      ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩ hSmooth hCompatε⟩

private theorem centeredEqualsCompatible (Ω : Domain d) (g₀ : BoundaryInput d (Fin m))
    (h : CompatibleOscillatingFlux Ω g₀) :
    centeredAverageLoad Ω g₀ = averageFlux g₀ ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, centeredOscillatingLoad Ω g₀ ε = diagonalDatum g₀ ε := by
  constructor
  · funext x
    simp [centeredAverageLoad, centerSurface, surfaceMean, h.2.1]
  · intro ε hε
    funext x
    simp [centeredOscillatingLoad, centerSurface, surfaceMean, (h.2.2 ε hε).2]

private theorem boundD
    (hFinite : RateDatumFinite.Stmt) (hRate : RateDirichletL2.Stmt)
    (hd : 2 ≤ d) (hm : 0 < m) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {ell : ℝ} {g : BoundaryInput d (Fin m)} {gbar : Field d m}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hgd : DirichletData Ω A H χstar g gbar) :
    ∀ σ > 0, ∃ C > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ u u₀,
      ClassicalDirichlet Ω (oscillating A ε) (diagonalDatum g ε) u →
      BoundedDirichlet Ω H gbar u₀ →
      LpBound 2 (bulk Ω) (u - u₀) (C * ε ^ (lowDimensionalBase d - σ)) := by
  intro σ hσ
  obtain ⟨k, C, hC, h⟩ := hRate Ω A H ell χ χstar hd hm he hs hc σ hσ
  obtain ⟨B, hB, hgb⟩ := hFinite Ω k g hg
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  intro ε hε u u₀ hu hu₀
  simpa [mul_right_comm] using h g B gbar hg hgb hgd ε hε u u₀ hu hu₀

private theorem boundPower
    (hFinite : RateDatumFinite.Stmt) (hL2 : RateDirichletL2.Stmt)
    (hSup : RateDirichletSup.Stmt) (hPower : RateDirichletPower.Stmt)
    (hd : 2 ≤ d) (hm : 0 < m) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {ell : ℝ} {g : BoundaryInput d (Fin m)} {gbar : Field d m}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hgd : DirichletData Ω A H χstar g gbar) :
    DirichletRate Ω A H g gbar (optimalBase d) := by
  refine hPower Ω A H g gbar ?_ (boundD hFinite hL2 hd hm he hs hg hc hgd)
  obtain ⟨B, hB, hgb⟩ := hFinite Ω 0 g hg
  obtain ⟨C, hC, hb⟩ := hSup Ω A H ell χ χstar hd hm he hs hc
  refine ⟨2 * (C * B), mul_pos (by norm_num) (mul_pos hC hB), ?_⟩
  intro ε hε u u₀ hu hu₀
  obtain ⟨h0, h⟩ := hb g B gbar u₀ hg hgb hgd hu₀
  obtain ⟨huLp, huBound⟩ := h ε u hε.1 hu
  refine ⟨huLp.sub hu₀.2.1, (lpNorm_sub_le huLp le_top).trans ?_⟩
  linarith

private theorem boundN
    (hFinite : RateDatumFinite.Stmt) (hRate : RateNeumannL2.Stmt)
    (hd : 2 ≤ d) (hm : 0 < m) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {ell : ℝ} {g₀ : BoundaryInput d (Fin m)}
    {g : BoundaryInput d (NeumannIndex d m)} {gbar : Point d → Vec (NeumannIndex d m)}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg₀ : SmoothDatum g₀) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hgd : NeumannData Ω A H χstar g gbar) :
    NeumannRate Ω A H g (centeredOscillatingLoad Ω g₀) (centeredAverageLoad Ω g₀) gbar
      (lowDimensionalBase d) := by
  intro σ hσ
  obtain ⟨k, C, hC, hb⟩ := hRate Ω A H ell χ χstar hd hm he hs hc σ hσ.1
  obtain ⟨D, hD, hgB⟩ := hFinite Ω k g hg
  obtain ⟨D₀, hD₀, hg₀B⟩ := hFinite Ω k g₀ hg₀
  refine ⟨C * (D₀ + D), mul_pos hC (add_pos hD₀ hD), ?_⟩
  intro ε hε u u₀ hu hu₀
  simpa [mul_right_comm, Pi.sub_def] using
    hb g₀ g D₀ D gbar hg₀ hg hg₀B hgB hgd ε ⟨hε.1, hε.2.le⟩ u u₀ hu hu₀

private theorem rateMonotone {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {g : BoundaryInput d (Fin m)} {gbar : Field d m} {r s : ℝ} (hrs : r ≤ s)
    (h : DirichletRate Ω A H g gbar s) : DirichletRate Ω A H g gbar r := by
  intro q δ hq hδ
  obtain ⟨C, hC, h⟩ := h q δ hq hδ
  refine ⟨C, hC, ?_⟩
  intro ε hε u v hu hv
  obtain ⟨hm, hb⟩ := h ε hε u v hu hv
  exact ⟨hm, hb.trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (sub_le_sub_right hrs δ)) hC.le⟩

private theorem coefficientSobolev
    (hFinite : RateCoefficientFinite.Stmt) (hSob : DataQuantitativeSobolev.Stmt)
    (hd : 2 ≤ d) (hm : 0 < m)
    {Ω : Domain d} {ell : ℝ} {A : Coeff d m} {χ χstar : Corrector d m} {H : Tensor d m}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hc : HasCells A χ χstar H)
    (p : ℝ) (hp : 1 ≤ p) :
    (∀ g gbar, SmoothDatum g → DirichletData Ω A H χstar g gbar →
      ∃ B, BoundaryWOneBound Ω p gbar B) ∧
    (∀ g gbar, SmoothDatum g → NeumannData Ω A H χstar g gbar →
      ∃ B, BoundaryWOneBound Ω p gbar B) := by
  obtain ⟨k, _, h⟩ := hSob d p hd hp
  obtain ⟨M, _, hM⟩ := hFinite A k hs
  obtain ⟨⟨C, _, hD⟩, ⟨K, _, hN⟩⟩ := And.intro
    ((h m hm).1 Ω ell M) ((h m hm).2 Ω ell M)
  exact ⟨fun g gbar hg hb => ⟨C * rmsC1 Ω g, (hD A g χ χstar H gbar he hs hM hg hc hb).2.2⟩,
    fun g gbar hg hb => ⟨K * rmsC1 Ω g, (hN A g χ χstar H gbar he hs hM hg hc hb).2.2⟩⟩

private theorem weakLpFromMemLp {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {p : ℝ} (hp : 0 < p) (hf : MemLp f (exponent p) μ) :
    WeakLp p μ f := by
  have hp₀ : exponent p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpTop : exponent p ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht : eLpNorm f (exponent p) μ ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le hf.eLpNorm_ne_top
  refine ⟨hf.aestronglyMeasurable, (eLpNorm f (exponent p) μ ^ p).toNNReal, ?_⟩
  intro t ht₀
  rw [ENNReal.coe_toNNReal ht]
  have hb := meas_ge_le_mul_pow_eLpNorm_enorm μ hp₀ hpTop
    (f := f) (ε := ENNReal.ofReal t) (ENNReal.ofReal_pos.mpr ht₀).ne' (by simp)
  have hs : {x | t < ‖f x‖} ⊆ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := fun x hx => by
    change ENNReal.ofReal t ≤ ‖f x‖ₑ
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (le_of_lt hx)
  refine (measure_mono hs).trans (hb.trans_eq ?_)
  rw [exponent, ENNReal.toReal_ofReal hp.le, mul_comm, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    ENNReal.ofReal_rpow_of_pos ht₀]

end BoundaryLayers.MainRates

namespace BoundaryLayers

open MainRates

/-- AKMP L267–278 and L289–301. -/
public theorem Combined.DirichletRate.of_inputs
    (hData : DataExists.Stmt)
    (hD : RateClassicalDirichlet.Stmt) (hLimit : RateBoundedDirichlet.Stmt)
    (hFinite : RateDatumFinite.Stmt) (hL2 : RateDirichletL2.Stmt)
    (hSup : RateDirichletSup.Stmt) (hPower : RateDirichletPower.Stmt) :
    Combined.DirichletRate.Stmt := by
  intro d m hd hm Ω ell A g he hs hg
  obtain ⟨χ, χstar, H, hc, _⟩ := CellHasCells.proof d m ell A he hs
  obtain ⟨gbar, hgb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).1 g hg
  exact ⟨χ, χstar, H, gbar, hc, hgb, boundedDirichletProblems hD hLimit hd he hs hg hc hgb,
    boundPower hFinite hL2 hSup hPower hd hm he hs hg hc hgb⟩

/-- SZ16 L173–185 and PROOF §6.4. -/
public theorem Combined.NeumannRate.of_inputs
    (hData : DataExists.Stmt)
    (hSob : DataQuantitativeSobolev.Stmt) (hCoeff : RateCoefficientFinite.Stmt)
    (hN : RateClassicalNeumann.Stmt) (hLimit : RateWeakNeumannSolve.Stmt)
    (hUnique : RateWeakNeumannUnique.Stmt) (hLoads : RateCenteredLoads.Stmt)
    (hFinite : RateDatumFinite.Stmt) (hL2 : RateNeumannL2.Stmt) :
    Combined.NeumannRate.Stmt := by
  intro d m hd hm Ω ell A g₀ g he hs hg₀ hg
  obtain ⟨χ, χstar, H, hc, _⟩ := CellHasCells.proof d m ell A he hs
  obtain ⟨gbar, hgb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).2 g hg
  obtain ⟨B, hB⟩ := (coefficientSobolev hCoeff hSob hd hm he hs hc 2 (by norm_num)).2 g gbar hg hgb
  obtain ⟨hInputs, hProblems⟩ := centeredNeumannProblems hN hLimit hUnique hLoads hd he hs
    hg₀ hg hc hgb.1 hB (Ioo 0 1) fun _ h => h.1
  exact ⟨hInputs, χ, χstar, H, gbar, hc, hgb, hProblems, boundN hFinite hL2 hd hm he hs hg₀ hg hc hgb⟩

/-- AKMP L254–278, using the stronger SZ17 L275–285 data estimate. -/
public theorem AKMP.Theorem11.of_inputs
    (hData : DataExists.Stmt)
    (hD : RateClassicalDirichlet.Stmt) (hLimit : RateBoundedDirichlet.Stmt)
    (hFinite : RateDatumFinite.Stmt) (hL2 : RateDirichletL2.Stmt)
    (hSup : RateDirichletSup.Stmt) (hPower : RateDirichletPower.Stmt)
    (hFrac : DataSZ16Sobolev.Stmt)
    (hSob : DataQuantitativeSobolev.Stmt) (hCoeff : RateCoefficientFinite.Stmt) :
    AKMP.Theorem11.Stmt := by
  intro d m hd hm ell _ Ω A g he hs hg
  obtain ⟨χ, χstar, H, hc, _⟩ := CellHasCells.proof d m ell A he hs
  obtain ⟨gbar, hgb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).1 g hg
  refine ⟨χ, χstar, H, gbar, hc, hgb, boundedDirichletProblems hD hLimit hd he hs hg hc hgb,
    ?_, ?_, ?_⟩
  · intro h₂ s hs₀ hs₁
    obtain ⟨k, _, h⟩ := hFrac d hd
    obtain ⟨M, _, hM⟩ := hCoeff A k hs
    obtain ⟨_, _, hₛ⟩ := (h m hm).2.1 h₂ Ω ell M s ⟨hs₀, by linarith⟩
    exact (hₛ A g χ χstar H gbar he hs hM hg hc hgb).2.2.1
  · intro h
    have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    let p : ℝ := 2 * ((d : ℝ) - 1) / 3
    have hp : 1 ≤ p := by dsimp [p]; linarith
    obtain ⟨_, _, G, hG, hLp, _⟩ :=
      (coefficientSobolev hCoeff hSob hd hm he hs hc p hp).1 g gbar hg hgb
    exact ⟨G, hG, weakLpFromMemLp (zero_lt_one.trans_le hp) hLp⟩
  · apply rateMonotone _ (boundPower hFinite hL2 hSup hPower hd hm he hs hg hc hgb)
    by_cases h₂ : d = 2
    · norm_num [akmpBase, optimalBase, h₂]
    · by_cases h₃ : d = 3 <;> norm_num [akmpBase, optimalBase, h₂, h₃]

/-- SZ16 L331–355 and the planar regularity in AKMP L1804–1819. -/
public theorem SZ16.Theorem12.of_inputs
    (hData : DataExists.Stmt) (hSob : DataSZ16Sobolev.Stmt)
    (hD : RateClassicalDirichlet.Stmt) (hLimit : RateBoundedDirichlet.Stmt)
    (hFinite : RateDatumFinite.Stmt) (hL2 : RateDirichletL2.Stmt) :
    SZ16.Theorem12.Stmt := by
  intro d hd
  obtain ⟨k, hk, h⟩ := hSob d hd
  refine ⟨k, hk, fun m hm => ⟨(h m hm).1, (h m hm).2.1, ?_⟩⟩
  intro Ω ell A g he hs hg
  obtain ⟨χ, χstar, H, hc, _⟩ := CellHasCells.proof d m ell A he hs
  obtain ⟨gbar, hgb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).1 g hg
  refine ⟨χ, χstar, H, gbar, hc, hgb, boundedDirichletProblems hD hLimit hd he hs hg hc hgb, ?_⟩
  intro _ σ hσ
  obtain ⟨C, hC, hb⟩ := boundD hFinite hL2 hd hm he hs hg hc hgb σ hσ
  exact ⟨C, hC, fun ε hε => hb ε ⟨hε.1, hε.2.le⟩⟩

/-- SZ16 L173–193 with the centered zeroth-order load. -/
public theorem SZ16.Theorem11.of_inputs (hCombined : Combined.NeumannRate.Stmt) (hSob : DataSZ16Sobolev.Stmt) :
    SZ16.Theorem11.Stmt := by
  intro d hd
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨k, hk, h⟩ := hSob d hd₂
  refine ⟨k, hk, fun m hm => ⟨(h m hm).2.2, ?_⟩⟩
  intro Ω ell A g₀ g he hs hg₀ hg
  obtain ⟨hInputs, χ, χstar, H, gbar, hc, hgb, hP, hR⟩ :=
    hCombined d m hd₂ hm Ω ell A g₀ g he hs hg₀ hg
  have neq : d ≠ 2 := by omega
  exact ⟨hInputs, χ, χstar, H, gbar, hc, hgb, hP, by simpa [lowDimensionalBase, neq] using hR⟩

/-- SZ16 L173–185 for compatible original loads. -/
public theorem SZ16.Theorem11Compatible.of_inputs (hCombined : Combined.NeumannRate.Stmt) :
    SZ16.Theorem11Compatible.Stmt := by
  intro d m hd hm Ω ell A g₀ g he hs hg₀ hg hCompat
  obtain ⟨_, χ, χstar, H, gbar, hc, hgb, hP, hR⟩ :=
    hCombined d m (by omega) hm Ω ell A g₀ g he hs hg₀ hg
  have neq : d ≠ 2 := by omega
  obtain ⟨havg, hmicro⟩ := centeredEqualsCompatible Ω g₀ hCompat
  rw [havg] at hP hR
  refine ⟨χ, χstar, H, gbar, hc, hgb, ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩, ?_⟩
  · intro ε hε
    simpa only [hmicro ε hε] using hP.2.2.2 ε hε
  · intro σ hσ
    obtain ⟨C, hC, h⟩ := hR σ (by simpa [lowDimensionalBase, neq] using hσ)
    refine ⟨C, hC, ?_⟩
    intro ε hε u u₀ hu hu₀
    rw [← hmicro ε hε] at hu
    simpa [lowDimensionalBase, neq] using h ε hε u u₀ hu hu₀

end BoundaryLayers
