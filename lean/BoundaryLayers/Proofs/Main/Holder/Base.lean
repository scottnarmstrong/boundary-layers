/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.SZ17
public import BoundaryLayers.Statements.Data.Formula
public import BoundaryLayers.Statements.Data.Regularity

import BoundaryLayers.Proofs.Cell.Effective.Main

/-! The Hölder consequences at SZ17 L302–304.
They follow from the Sobolev regularity. -/

open MeasureTheory

namespace BoundaryLayers.MainHolder

private theorem holderRepresentative {d : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Domain d} {u v : Point d → Vec ι} {B : ℝ → ℝ}
    (hv : v =ᵐ[surface Ω] u) (hB : ∀ α, 0 < α → α < 1 → 0 ≤ B α)
    (hb : ∀ α, 0 < α → α < 1 → DataHolderBound Ω α v (B α)) :
    HolderRepresentative Ω u := by
  refine ⟨v, hv, fun α ha hα => ?_⟩
  refine ⟨B α + 1, add_pos_of_nonneg_of_pos (hB α ha hα) zero_lt_one, ?_⟩
  intro x hx y hy
  exact (hb α ha hα x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg dist_nonneg _))

end BoundaryLayers.MainHolder

namespace BoundaryLayers

/-- The Dirichlet Hölder consequence of SZ17 L302–304. -/
public theorem SZ17.HolderDirichlet.of_inputs (hData : DataExists.Stmt)
    (hHolder : DataQuantitativeHolder.Stmt) : SZ17.HolderDirichlet.Stmt := by
  intro d m hd hm Ω ell A f he hs hf
  obtain ⟨χ, χstar, H, hc, _⟩ := CellHasCells.proof d m ell A he hs
  obtain ⟨fbar, hfb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).1 f hf
  obtain ⟨C, hC, hD, _⟩ := hHolder d m hd hm Ω ell A χ χstar H he hs hc
  obtain ⟨v, hv, _, hb⟩ := hD f fbar hf hfb
  exact ⟨χ, χstar, H, fbar, hc, hfb, MainHolder.holderRepresentative hv
    (fun α ha hα => mul_nonneg (hC α ha hα).le (Real.sqrt_nonneg _)) hb⟩

/-- The Neumann Hölder consequence of SZ17 L302–304. -/
public theorem SZ17.HolderNeumann.of_inputs (hData : DataExists.Stmt)
    (hHolder : DataQuantitativeHolder.Stmt) : SZ17.HolderNeumann.Stmt := by
  intro d m hd hm Ω ell A g he hs hg
  obtain ⟨χ, χstar, H, hc, _⟩ := CellHasCells.proof d m ell A he hs
  obtain ⟨gbar, hgb⟩ := (hData d m hd hm Ω ell A χ χstar H he hs hc).2 g hg
  obtain ⟨C, hC, _, hN⟩ := hHolder d m hd hm Ω ell A χ χstar H he hs hc
  obtain ⟨v, hv, _, hb⟩ := hN g gbar hg hgb
  exact ⟨χ, χstar, H, gbar, hc, hgb, MainHolder.holderRepresentative hv
    (fun α ha hα => mul_nonneg (hC α ha hα).le (Real.sqrt_nonneg _)) hb⟩

end BoundaryLayers
