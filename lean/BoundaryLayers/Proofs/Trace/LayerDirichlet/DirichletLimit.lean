/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Layers
public import BoundaryLayers.Statements.Phase.Reciprocity
public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! NOTE §6, NOTE §2. For the lifted Dirichlet problem of SZ17 L565–585,
test the cross-normal flux estimate against the smooth flux difference itself.
 -/

open MeasureTheory
open scoped ENNReal

namespace BoundaryLayers

private theorem dual_self {d : ℕ} {ι : Type} [Fintype ι]
    (parseval : PhaseSpectrumParseval.Stmt) (f : Point d → Vec ι)
    (hf : TorusSmooth f) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ φ, TorusSmooth φ → |phasePair f φ| ≤ B * normLp 2 (torus d) φ) :
    LpBound 2 (torus d) f B := by
  have hm := (parseval f hf).1
  have he : phasePair f f = normLp 2 (torus d) f ^ 2 := by
    rw [TailAux.normLpTwoSq hm]
    simp only [phasePair, average, real_inner_self_eq_norm_sq]
  have hself := h f hf
  rw [he, abs_of_nonneg (sq_nonneg _)] at hself
  refine ⟨?_, ?_⟩
  · simpa [exponent] using hm
  · by_contra! hc
    have hn : 0 < normLp 2 (torus d) f := hB.trans_lt hc
    nlinarith [mul_pos (sub_pos.mpr hc) hn]

public theorem TraceDirichletLipschitz.of_inputs (pair : PhaseDirichletPair.Stmt)
    (parseval : PhaseSpectrumParseval.Stmt) : TraceDirichletLipschitz.Stmt := by
  intro d hd
  obtain ⟨k, hk⟩ := pair d hd
  refine ⟨k, ?_⟩
  intro m ell M hm hell hM
  obtain ⟨C, hC, h⟩ := hk m ell M hm hell hM
  refine ⟨C, hC, ?_⟩
  intro A g B V hA hsm hcoeff hg hjet hv n n' hn hn'
  obtain ⟨hface, hfirst, hdual⟩ :=
    h A g B hsm hA hcoeff hg hjet n n' (V n) (V n') hn hn' (hv n hn) (hv n' hn')
  refine ⟨hfirst, ?_⟩
  have hB : 0 ≤ B := by
    by_contra! hneg
    have hnorm : 0 ≤ normLp 2 (torus d) (traceFlux A n (V n)) := lpNorm_nonneg
    linarith [hfirst.2, mul_neg_of_pos_of_neg hC hneg]
  apply dual_self parseval _ hface _ (by positivity)
  exact hdual

end BoundaryLayers
