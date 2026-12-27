/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Recursion
public import BoundaryLayers.Defs.Main.BoundaryNorms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Data, solutions, norms and examples for the expansion. Expansion paper, Sections 1 and 2.4. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Size of the data in `C^k` on the closed domain times the torus. -/
def DataBound (Ω : SmoothDomain d) (k : ℕ) (N : ℝ) (f : TwoScale d m) : Prop :=
  ∀ i ≤ k, ∀ x ∈ closure Ω.interior, ∀ y, ‖iteratedFDeriv ℝ i f (x, y)‖ ≤ N

/-- Size of a boundary datum in `C^k` on the boundary times the torus: derivatives of its extension by the foot
map. -/
def BoundaryDataBound {Ω : SmoothDomain d} (col : Collar Ω) (k : ℕ) (N : ℝ) (g : TwoScale d m) : Prop :=
  ∀ i ≤ k, ∀ x ∈ col.region, ∀ y,
    ‖iteratedFDeriv ℝ i (fun z : Point d × Point d => g (col.foot z.1, z.2)) (x, y)‖ ≤ N

/-- `-div A(x/ε)∇u = f(x,x/ε)` in the domain, `u = g(x,x/ε)` on its boundary. -/
structure Solves (Ω : SmoothDomain d) (A : Coeff d m) (f g : TwoScale d m) (ε : ℝ) (u : Field d m) :
    Prop where
  smooth : SmoothNear (closure Ω.interior) u
  equation : ∀ x ∈ Ω.interior,
    -∑ i, derivCoord i (fun x => act (A (ε⁻¹ • x)) (fun k => derivCoord k u x) i) x = f (x, ε⁻¹ • x)
  trace : ∀ p ∈ Ω.boundary, u p = g (p, ε⁻¹ • p)

/-- The factor `ℓ_r` in the `L^r` estimates: one for `r = ∞`, logarithmic for `r = 1`. -/
def loss (ε : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1 else if r = 1 then 1 + Real.log ε⁻¹
    else min (1 + Real.log ε⁻¹) (r.toReal - 1)⁻¹ ^ r.toReal⁻¹

/-- The datum oscillates along the boundary near one point `p₀`. -/
def Oscillates (Ω : SmoothDomain d) (g : TwoScale d m) : Prop :=
  ∃ p₀ ∈ Ω.boundary, ∀ y, ∃ v, inner ℝ (Ω.normal p₀) v = 0 ∧ g (p₀, y + v) ≠ g (p₀, y)

/-- The coefficients of the Laplace operator. -/
def identityCoeff (d m : ℕ) : Coeff d m := fun _ i j => if i = j then 1 else 0

/-- The boundary has the constant normal `ν` near one of its points. -/
def FlatPiece (Ω : SmoothDomain d) (ν : Point d) : Prop :=
  ∃ p₀ ∈ Ω.boundary, ∃ s > 0, ∀ p ∈ Ω.boundary, Dist.dist p p₀ < s → Ω.normal p = ν

end BoundaryLayers
