/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.SZ16
public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Cell.Potentials
public import BoundaryLayers.Statements.Rate.HigherExpansion
public import BoundaryLayers.Statements.Rate.Problems

/-! SZ16, Theorem 9.1 (L3471–3507), from the background theorems named as hypotheses. -/

open MeasureTheory Set

namespace BoundaryLayers.MainHigher

variable {d m : ℕ}

/-- Each entry of the third-order coefficient in SZ16 L3557–3567 is integrable. -/
private theorem thirdOrderIntegrandIntegrable (hFlux : CellThirdFlux.Stmt)
    {A : Coeff d m} {χ : Corrector d m} {Φ : FluxPotential d m} {ψ : SecondCorrector d m}
    (hs : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (hΦ : HasFluxPotential A (effective A χ) χ Φ)
    (hψ : HasSecondCorrectors A (effective A χ) χ ψ) (k i l : Fin d) (α β : Fin m) :
    Integrable (thirdOrderIntegrand A χ Φ ψ k i l α β) (torus d) := by
  have h := ((hFlux d m A χ Φ ψ hs hχ hΦ hψ k l β).1 i).2.1
  exact (EuclideanSpace.proj α : Value m →L[ℝ] ℝ).integrable_comp h

private theorem effectiveElliptic {A : Coeff d m} {H : Tensor d m} {χ χstar : Corrector d m}
    (h : HasCells A χ χstar H) : ∃ ell, Elliptic ell (fun _ => H) := by
  obtain ⟨_, _, _, _, _, _, _, _, ell, _, he, _⟩ := h
  exact ⟨ell, he⟩

private theorem constantSmooth {S : Set (Point d)} (H : Tensor d m) :
    SmoothCoeffNear S (fun _ => H) := by
  intro i j α β
  exact ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩

private theorem oscillatingSmooth {S : Set (Point d)} {A : Coeff d m}
    (hs : SmoothCoefficients A) (ε : ℝ) : SmoothCoeffNear S (oscillating A ε) := by
  intro i j α β
  exact ⟨univ, isOpen_univ, subset_univ _, ((hs.2 i j α β).comp
    (contDiff_id.const_smul ε⁻¹)).contDiffOn⟩

end BoundaryLayers.MainHigher

namespace BoundaryLayers

/-- Assemble SZ16 L3483–3507 from the cell, solvability and expansion results. -/
public theorem SZ16.Theorem91.of_inputs
    (hCell : CellHasCells.Stmt) (hPot : CellHigherOrderBounds.Stmt) (hFlux : CellThirdFlux.Stmt)
    (hN : RateClassicalNeumann.Stmt) (hUnique : RateWeakNeumannUnique.Stmt)
    (hExpansion : RateHigherExpansion.Stmt) : SZ16.Theorem91.Stmt := by
  intro d m hd hm Ω ell A he hs
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨χ, χstar, H, hc, _⟩ := hCell d m ell A he hs
  obtain ⟨_, _, hPotentials⟩ := hPot d m ell he.1
  obtain ⟨Φ, ψ, Ψ, hΦ, hψ, hΨ, _⟩ := hPotentials A χ he hs hc.1
  have hH : H = effective A χ := hc.2.2.2.2.2.2.1
  have hΦ' : HasFluxPotential A H χ Φ := hH ▸ hΦ
  have hψ' : HasSecondCorrectors A H χ ψ := hH ▸ hψ
  obtain ⟨ell₀, he₀⟩ := MainHigher.effectiveElliptic hc
  obtain ⟨C, K, hC, hK, hExp⟩ := hExpansion Ω A H ell χ χstar Φ ψ Ψ
    hd hm he hs hc hΦ' hψ' hΨ
  refine ⟨χ, χstar, H, Φ, ψ, C, K, hc, hΦ', hψ', ?_, hC, hK, ?_⟩
  · exact MainHigher.thirdOrderIntegrandIntegrable hFlux hs hc.1 hΦ hψ
  · intro F g hF hg hcompat
    obtain ⟨u₀, h₀, h₀unique⟩ := hN Ω (fun _ => H) ell₀ F g hd₂ he₀
      (MainHigher.constantSmooth H) hF hg hcompat
    obtain ⟨gstar, vbl, hq, hint, hv, hr⟩ := hExp F g u₀ h₀
    refine ⟨?_, u₀, gstar, vbl, h₀, h₀unique, hq, hint, hv, ?_, hr⟩
    · intro ε _
      exact hN Ω (oscillating A ε) ell F g hd₂
        ⟨he.1, fun y => he.2 (ε⁻¹ • y)⟩ (MainHigher.oscillatingSmooth hs ε) hF hg hcompat
    · intro v h
      exact hUnique Ω H ell₀ hd₂ he₀ _ v vbl _ h hv

end BoundaryLayers
