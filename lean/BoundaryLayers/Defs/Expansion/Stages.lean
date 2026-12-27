/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Estimates

/-! The estimates which are proved together by induction on the order. Expansion paper, Section 7. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The lengths `Λ_j(x)`: the global length `q³ + δ(x)`, and the length of every later piece close to `x`.
Expansion paper, (7.1). -/
def IsLength (Ω : SmoothDomain d) (q : ℝ) (P : Patches d) (j : ℕ) (x : Point d) (s : ℝ) : Prop :=
  s = q ^ 3 + Ω.dist x ∨ ∃ β, j < P.birth β ∧ s = q ^ 3 * P.scale β ∧
    ∃ p ∈ P.support Ω β, Dist.dist x p ≤ (2 ^ (j + 2))⁻¹ * q ^ 2

/-- `|h|_{r,s}(x) ≤ B`. Expansion paper, Section 7. -/
def PointBound (r : ℕ) (s : ℝ) (x : Point d) (B : ℝ) (h : TwoScale d m) : Prop :=
  JetBound (slowScale d (Point d) s) r ({x} ×ˢ univ) (fun _ => B) h

/-- Expansion paper, (7.2), with the constant `Θ` for `C q^j`. -/
structure InteriorBounds {P : Patches d} (Ω : SmoothDomain d) (q : ℝ) (j r : ℕ) (Θ : ℝ) (E : Fields d m P) :
    Prop where
  bulk : ∀ x ∈ closure Ω.interior, ∀ s, IsLength Ω q P j x s → PointBound r s x Θ fun z => E.v j z.1
  flux : ∀ x ∈ closure Ω.interior, ∀ s, IsLength Ω q P j x s → ∀ i, PointBound r s x (Θ / s) (E.F j i)
  cell : ∀ x ∈ closure Ω.interior, ∀ s, IsLength Ω q P j x s → PointBound r s x (Θ * (q ^ 4 / s)) (E.K (j + 1))

/-- Expansion paper, (7.3), with the constant `Θ` for `C q^j`. The remainders and fluxes are layer fields with rapid
decay, as in Proposition 6.1. -/
structure PieceBounds {P : Patches d} {Ω : SmoothDomain d} (col : Collar Ω) (q : ℝ) (j r M : ℕ) (Θ : ℝ)
    (E : Fields d m P) (α : Fin P.card) : Prop where
  layer_field : RapidLayer col (P.support Ω α) (E.Z α j) ∧ ∀ i, RapidLayer col (P.support Ω α) (E.Q α j i)
  tail_field : IsTraceField col (P.support Ω α) (E.b α j)
  free : ∀ p ∈ col.region, IsFree (P.ref α) fun y => E.b α j (p, y)
  tail : JetBound (slowScale d (Point d) (q ^ 3 * P.scale α)) r (col.region ×ˢ univ) (fun _ => Θ) (E.b α j)
  step : StepBounds col (P.ref α) (q ^ 3 * P.scale α) (P.scale α) r M Θ (E.Z α j) (E.Q α j)

/-- The two identities for the fluxes. Expansion paper, (7.4). -/
def FluxIdentities {P : Patches d} (Ω : SmoothDomain d) (f : TwoScale d m) (ε : ℝ) (j : ℕ) (E : Fields d m P) :
    Prop :=
  ∀ x ∈ closure Ω.interior,
    (average fun y => ∑ i, slowD i (E.F j i) (x, y)) = (if j = 0 then -average fun y => f (x, y) else 0) ∧
    ∀ y, ∑ i, fastD i (E.F j i) (x, y) =
      -ε • (∑ i, slowD i (previous 0 E.F j i) (x, y) + if j = 1 then f (x, y) else 0)

end BoundaryLayers
