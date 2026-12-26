/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Regularity

/-! Integer-order Sobolev embedding and smooth extension for local regularity. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.3, used before applying whole-space Sobolev embedding. Reflect finite-order
weak jets in a flat patch. The constant depends on the dimension and order. -/
def FlatJetExtend.Stmt : Prop :=
  ∀ {q : ℕ} (flat : Bool) (k : ℕ), ∃ C > 0,
    ∀ {m : ℕ} (u : Field (q + 1) m) (J : List (Fin (q + 1)) → Field (q + 1) m) (N : ℝ),
      let D := flatRegion q flat
      let K := D ∩ Metric.ball 0 1
      0 ≤ N → HasWeakJet k K u J →
      (∀ w : List (Fin (q + 1)), w.length ≤ k → normLp 2 (volume.restrict K) (J w) ≤ N) →
      ∃ (V : Field (q + 1) m) (JV : List (Fin (q + 1)) → Field (q + 1) m),
        HasWeakJet k univ V JV ∧ V =ᵐ[volume.restrict (D ∩ Metric.ball 0 (1 / 2))] u ∧
        ∀ w : List (Fin (q + 1)), w.length ≤ k →
          JV w =ᵐ[volume.restrict (Metric.closedBall (0 : Point (q + 1)) 2)ᶜ] 0 ∧
          normLp 2 volume (JV w) ≤ C * N

/-- PROOF §1.3, used for the pointwise regularity estimates. Enough integer-order
weak derivatives of a supported field give a C^j representative and pointwise bounds.
The constant depends on the dimension, order and support radius. -/
def SupportedJetEmbed.Stmt : Prop :=
  ∀ {d : ℕ} (j : ℕ) (R : ℝ), 0 < R → ∃ C > 0,
    ∀ {m : ℕ} (u : Field d m) (J : List (Fin d) → Field d m) (N : ℝ),
      0 ≤ N → HasWeakJet (j + d) univ u J →
      (∀ w : List (Fin d), w.length ≤ j + d →
        J w =ᵐ[volume.restrict (Metric.closedBall (0 : Point d) R)ᶜ] 0 ∧
        normLp 2 volume (J w) ≤ N) →
      ∃ v : Field d m, ContDiff ℝ (j : ℕ∞ω) v ∧ v =ᵐ[volume] u ∧
        ScaledDerivBound j 1 univ (C * N) v

/-- PROOF §1.3, used in §1.2 to return one smooth extension of the representative.
Compatible finite-order representatives on a flat cap give one smooth field there. -/
def FlatSmoothExtend.Stmt : Prop :=
  ∀ {q m : ℕ} (flat : Bool) (u : Field (q + 1) m),
    let D := flatRegion q flat
    (∀ j : ℕ, ∃ v : Field (q + 1) m, ContDiff ℝ (j : ℕ∞ω) v ∧
      v =ᵐ[volume.restrict (D ∩ Metric.ball 0 1)] u) →
    ∃ v : Field (q + 1) m, SmoothPatch D 0 (1 / 2) v ∧
      v =ᵐ[volume.restrict (D ∩ Metric.ball 0 (1 / 2))] u

end BoundaryLayers
