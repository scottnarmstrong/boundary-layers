/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.SZ17
public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Data.Regularity
public import BoundaryLayers.Statements.Rate.Problems

/-! SZ17, Theorems 1.1 and 1.2 (L274–300), from the background theorems named as hypotheses. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace BoundaryLayers.MainData

variable {d m : ℕ}

private theorem oscillatingSmooth {S : Set (Point d)} {A : Coeff d m}
    (hs : SmoothCoefficients A) (ε : ℝ) : SmoothCoeffNear S (oscillating A ε) := by
  intro i j α β
  exact ⟨univ, isOpen_univ, subset_univ _, ((hs.2 i j α β).comp
    (contDiff_id.const_smul ε⁻¹)).contDiffOn⟩

/-- The first-order conormal problems in SZ17 L214–244 use zero zeroth-order load. -/
private theorem zeroNeumannProblems
    (hN : RateClassicalNeumann.Stmt) (hlim : RateWeakNeumannSolve.Stmt)
    (hunique : RateWeakNeumannUnique.Stmt) (hload : RateCenteredLoads.Stmt)
    (hd : 2 ≤ d) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {ell : ℝ} {g : BoundaryInput d (NeumannIndex d m)}
    {gbar : Point d → Vec (NeumannIndex d m)} (he : Elliptic ell A)
    (hs : SmoothCoefficients A) (hg : SmoothDatum g) (hc : HasCells A χ χstar H)
    (hgb : MemLp gbar ⊤ (surface Ω)) {B : ℝ} (hW : BoundaryWOneBound Ω 2 gbar B) :
    NeumannProblems Ω A H g 0 0 gbar (Ioc 0 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, ell₀, _, he₀, _⟩ := hc
  obtain ⟨_, _, hloads⟩ := hload Ω hd
  have hzero : SmoothDatum (0 : BoundaryInput d (Fin m)) :=
    ⟨contDiff_const, fun _ _ _ => rfl⟩
  obtain ⟨_, hCompat, _, _, hMicro⟩ := hloads 0 g hzero hg
  have hAverageZero : centeredAverageLoad Ω (0 : BoundaryInput d (Fin m)) = 0 := by
    funext x
    simp [centeredAverageLoad, centerSurface, surfaceMean, averageFlux, average]
  have hOscillatingZero : centeredOscillatingLoad Ω (0 : BoundaryInput d (Fin m)) = 0 := by
    funext ε x
    simp [centeredOscillatingLoad, centerSurface, surfaceMean, diagonalDatum]
  rw [hAverageZero] at hCompat
  rw [hOscillatingZero] at hMicro
  obtain ⟨u₀, hu₀⟩ := hlim Ω H ell₀ hd he₀ 0 0 gbar B (by simp) (by simp) hCompat hW
  refine ⟨hCompat.2.1, hgb, ⟨u₀, hu₀, ?_⟩, ?_⟩
  · intro v hv
    exact hunique Ω H ell₀ hd he₀ _ v u₀ _ hv hu₀
  · intro ε hε
    obtain ⟨_, _, _, hSmooth, hCompatε, hIntegrable, _⟩ := hMicro ε hε.1
    exact ⟨hIntegrable, hN Ω (oscillating A ε) ell 0 _ hd
      ⟨he.1, fun y => he.2 (ε⁻¹ • y)⟩ (oscillatingSmooth hs ε)
      ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩ hSmooth hCompatε⟩

/-- The microscopic and effective Dirichlet problems in SZ17 L178–207. -/
private theorem boundedDirichletProblems
    (hD : RateClassicalDirichlet.Stmt) (hlim : RateBoundedDirichlet.Stmt)
    (hd : 2 ≤ d) {Ω : Domain d} {A : Coeff d m} {H : Tensor d m}
    {χ χstar : Corrector d m} {ell : ℝ} {g : BoundaryInput d (Fin m)} {gbar : Field d m}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hg : SmoothDatum g)
    (hc : HasCells A χ χstar H) (hgb : DirichletData Ω A H χstar g gbar) :
    DirichletProblems Ω A H g gbar := by
  obtain ⟨_, _, _, _, _, _, _, _, ell₀, _, he₀, _⟩ := hc
  obtain ⟨_, _, hlimit⟩ := hlim Ω H ell₀ hd he₀
  refine ⟨(hlimit gbar hgb.1).1, ?_⟩
  intro ε _
  have hdiag : ContDiff ℝ ∞ (diagonalDatum g ε) :=
    hg.1.comp (contDiff_id.prodMk (contDiff_id.const_smul ε⁻¹))
  exact hD Ω (oscillating A ε) ell _ hd ⟨he.1, fun y => he.2 (ε⁻¹ • y)⟩
    (oscillatingSmooth hs ε) ⟨univ, isOpen_univ, subset_univ _, hdiag.contDiffOn⟩

/-- Specialize the quantitative estimates of SZ17 L279–285 and L293–299
at a finite coefficient bound for the chosen derivative order. -/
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
  obtain ⟨hD, hN⟩ := h m hm
  obtain ⟨C, _, hD⟩ := hD Ω ell M
  obtain ⟨K, _, hN⟩ := hN Ω ell M
  exact ⟨fun g gbar hg hb => ⟨C * rmsC1 Ω g, (hD A g χ χstar H gbar he hs hM hg hc hb).2.2⟩,
    fun g gbar hg hb => ⟨K * rmsC1 Ω g, (hN A g χ χstar H gbar he hs hM hg hc hb).2.2⟩⟩

end BoundaryLayers.MainData

namespace BoundaryLayers

/-- SZ17 L274–286, using the surface regularity argument at L1125–1154. -/
public theorem SZ17.Theorem11.of_inputs
    (hCell : CellHasCells.Stmt) (hData : DataExists.Stmt)
    (hSob : DataQuantitativeSobolev.Stmt) (hCoeff : RateCoefficientFinite.Stmt)
    (hD : RateClassicalDirichlet.Stmt) (hLimit : RateBoundedDirichlet.Stmt) :
    SZ17.Theorem11.Stmt := by
  constructor
  · intro d p hd hp
    obtain ⟨k, hk, h⟩ := hSob d p hd hp.le
    exact ⟨k, hk, fun m hm => (h m hm).1⟩
  · intro d m hd hm Ω ell A g he hs hg
    obtain ⟨χ, χstar, H, hc, _⟩ := hCell d m ell A he hs
    obtain ⟨gbar, hgb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).1 g hg
    exact ⟨χ, χstar, H, gbar, hc, hgb, MainData.boundedDirichletProblems hD hLimit hd he hs hg hc hgb,
      fun p hp => (MainData.coefficientSobolev hCoeff hSob hd hm he hs hc p hp.le).1 g gbar hg hgb⟩

/-- SZ17 L288–300 and L1854–1857, with the normalized problems of L214–244. -/
public theorem SZ17.Theorem12.of_inputs
    (hCell : CellHasCells.Stmt) (hData : DataExists.Stmt)
    (hSob : DataQuantitativeSobolev.Stmt) (hCoeff : RateCoefficientFinite.Stmt)
    (hN : RateClassicalNeumann.Stmt) (hLimit : RateWeakNeumannSolve.Stmt)
    (hUnique : RateWeakNeumannUnique.Stmt) (hLoads : RateCenteredLoads.Stmt) :
    SZ17.Theorem12.Stmt := by
  constructor
  · intro d p hd hp
    obtain ⟨k, hk, h⟩ := hSob d p hd hp.le
    exact ⟨k, hk, fun m hm => (h m hm).2⟩
  · intro d m hd hm Ω ell A g he hs hg
    obtain ⟨χ, χstar, H, hc, _⟩ := hCell d m ell A he hs
    obtain ⟨gbar, hgb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).2 g hg
    have hb := fun p hp => (MainData.coefficientSobolev hCoeff hSob hd hm he hs hc p hp).2 g gbar hg hgb
    obtain ⟨_, hB⟩ := hb 2 (by norm_num)
    have hProblems := MainData.zeroNeumannProblems hN hLimit hUnique hLoads hd he hs hg hc hgb.1 hB
    exact ⟨χ, χstar, H, gbar, hc, hgb, hProblems, fun p hp => hb p hp.le⟩

end BoundaryLayers
