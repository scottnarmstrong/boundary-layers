/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.LayerStep

/-! The recursion for all fields of the expansion, and the approximation. Expansion paper, Section 2.3. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- A field depending on the point `x` of the domain and the phase `y`. -/
abbrev TwoScale (d m : ℕ) := Point d × Point d → Value m

def slowD (i : Fin d) (K : TwoScale d m) (z : Point d × Point d) : Value m := fderiv ℝ K z (basis i, 0)
def fastD (i : Fin d) (K : TwoScale d m) (z : Point d × Point d) : Value m := fderiv ℝ K z (0, basis i)

/-- The field `χ(y) ∇v(x)`. -/
def firstCell (χ : Corrector d m) (v : Field d m) : TwoScale d m :=
  fun z => ∑ k, ∑ β, derivCoord k v z.1 β • χ k β z.2

/-- All fields of the expansion through order `J`. -/
structure Fields (d m : ℕ) (P : Patches d) where
  /-- half-space solutions, their remainders, fluxes and tails, for each patch and order -/
  W : Fin P.card → ℕ → LayerField d m
  Z : Fin P.card → ℕ → LayerField d m
  Q : Fin P.card → ℕ → Fin d → LayerField d m
  b : Fin P.card → ℕ → Point d × Point d → Value m
  /-- cells and fluxes in the domain -/
  K : ℕ → TwoScale d m
  c : ℕ → TwoScale d m
  Pc : ℕ → Fin d → TwoScale d m
  F : ℕ → Fin d → TwoScale d m
  /-- homogenized fields -/
  v : ℕ → Field d m

/-- The previous member of a sequence, zero before the start `l`. -/
def previous {E : Type*} [Zero E] (l : ℕ) (X : ℕ → E) (j : ℕ) : E := if j ≤ l then 0 else X (j - 1)

/-- The recursion. It has exactly one solution on the closed domain, see `Expansion.Solvable`. -/
structure IsExpansion {Ω : SmoothDomain d} (col : Collar Ω) (A : Coeff d m)
    (χ : Corrector d m) (f g : TwoScale d m) (ε : ℝ) (J : ℕ) (P : Patches d)
    (E : Fields d m P) : Prop where
  /-- step 1: one half-space problem on every patch which is already present -/
  layer : ∀ α, ∀ j ≤ J, P.birth α ≤ j →
    LayerStep col A ε (P.ref α)
      (fun z => if j = P.birth α then
        P.weight α (col.foot z.1) • ((if j = 0 then g (col.foot z.1, z.2) else 0) - E.K j (col.foot z.1, z.2))
        else 0)
      (previous (P.birth α) (E.Z α) j) (previous (P.birth α) (E.Q α) j)
      (E.W α j) (E.Z α j) (E.Q α j) (E.b α j)
  /-- step 2: one periodic cell problem -/
  cell_start : E.K 0 = 0
  cell_smooth : ∀ j ≤ J, SmoothNear (closure Ω.interior ×ˢ univ) (E.c j) ∧
    ∀ x ∈ closure Ω.interior, Periodic (fun y => E.c j (x, y)) ∧ average (fun y => E.c j (x, y)) = 0
  cell_flux : ∀ j ≤ J, ∀ z i,
    E.Pc j i z = act (A z.2) (fun k => slowD k (E.K j) z + fastD k (E.c j) z) i
  cell_equation : ∀ j ≤ J, ∀ x ∈ closure Ω.interior, ∀ y,
    ∑ i, fastD i (E.Pc j i) (x, y) =
      -ε • (∑ i, slowD i (previous 0 E.F j i) (x, y) + if j = 1 then f (x, y) else 0)
  /-- step 3: one homogenized problem in the domain, whose data carry the whole tails -/
  bulk_smooth : ∀ j ≤ J, SmoothNear (closure Ω.interior) (E.v j)
  bulk_equation : ∀ j ≤ J, ∀ x ∈ Ω.interior,
    -∑ i, derivCoord i (fun x => act (effective A χ) (fun k => derivCoord k (E.v j) x) i +
        average fun y => E.Pc j i (x, y)) x =
      if j = 0 then average (fun y => f (x, y)) else 0
  bulk_trace : ∀ j ≤ J, ∀ p ∈ Ω.boundary,
    E.v j p = ∑ α with P.birth α ≤ j, E.b α j (p, ε⁻¹ • p)
  next_cell : ∀ j ≤ J, ∀ z, E.K (j + 1) z = ε • (E.c j z + firstCell χ (E.v j) z)
  next_flux : ∀ j ≤ J, ∀ z i, E.F j i z = E.Pc j i z +
    act (A z.2) (fun k => derivCoord k (E.v j) z.1 + fastD k (firstCell χ (E.v j)) z) i

/-- The term `V_j`, evaluated at `y = x/ε`, `p` the foot of `x`, `t = δ/ε`. -/
def term {Ω : SmoothDomain d} (col : Collar Ω) (ε : ℝ) (P : Patches d) (E : Fields d m P) (j : ℕ) :
    Field d m := fun x =>
  let y := ε⁻¹ • x
  let t := Ω.dist x / ε
  E.v j x + col.η t • E.K j (x, y) + (1 - col.η t) • E.K (j + 1) (x, y) +
    col.ζ (Ω.dist x) • ∑ α with P.birth α ≤ j, E.Z α j (col.foot x, y, t)

/-- `w_J`. -/
def approximation {Ω : SmoothDomain d} (col : Collar Ω) (ε : ℝ) (J : ℕ) (P : Patches d)
    (E : Fields d m P) : Field d m := fun x => ∑ j ∈ Finset.range (J + 1), term col ε P E j x

end BoundaryLayers
