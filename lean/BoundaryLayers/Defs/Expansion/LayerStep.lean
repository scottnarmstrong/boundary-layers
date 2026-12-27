/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Patches
public import BoundaryLayers.Defs.Main.Cells

/-! The frozen operators and one half-space problem of the recursion. Expansion paper, Section 2.3, Step 1. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The coefficient applied to a gradient `G`, whose row `j` is the derivative in direction `j`. -/
def act (A : Tensor d m) (G : Fin d → Value m) (i : Fin d) : Value m :=
  vec fun α => ∑ j, ∑ β, A i j α β * G j β

/-- A field depending on the slow point `p`, the phase `y` and the scaled depth `t`. -/
abbrev LayerField (d m : ℕ) := Point d × Point d × ℝ → Value m

/-- `D = ∇_y - ν ∂_t`, component `i`. -/
def frozenD (ν : Point d) (i : Fin d) (W : LayerField d m) (z : Point d × Point d × ℝ) : Value m :=
  fderiv ℝ W z (0, basis i, -ν i)

/-- `R = -(n(p) - ν) ∂_t + ε κ(ε t) dπ(p - ε t n)ᵀ ∇_p`, component `i`, at the foot `p` of the slow point: the
difference between the physical gradient, multiplied by `ε`, and `D`. -/
def defect {Ω : SmoothDomain d} (col : Collar Ω) (ε : ℝ) (ν : Point d) (i : Fin d)
    (W : LayerField d m) (z : Point d × Point d × ℝ) : Value m :=
  let p := col.foot z.1
  let t := z.2.2
  (ν i - Ω.normal p i) • fderiv ℝ W (p, z.2) (0, 0, 1) +
    (ε * col.κ (ε * t)) •
      fderiv ℝ W (p, z.2) (fderiv ℝ col.foot (p - (ε * t) • Ω.normal p) (basis i), 0, 0)

/-- The set where the layers live: slow point in the collar, any phase, depth `t ≥ 0`. -/
def layerSet {Ω : SmoothDomain d} (col : Collar Ω) : Set (Point d × Point d × ℝ) :=
  {z | z.1 ∈ col.region ∧ 0 ≤ z.2.2}

/-- One half-space problem with frozen normal `ν` and trace `h`: `W` is its finite-energy solution, `Q` the
flux, `b` the whole tail, `Z` the solution minus its tail. `Z'`, `Q'` come from the previous order. The formulas for
`Q` and `Z` hold for all values of the variables, so that `Q` and `Z` are smooth near the depth `t = 0`. -/
structure LayerStep {Ω : SmoothDomain d} (col : Collar Ω) (A : Coeff d m) (ε : ℝ) (ν : Point d)
    (h : Point d × Point d → Value m) (Z' : LayerField d m) (Q' : Fin d → LayerField d m)
    (W Z : LayerField d m) (Q : Fin d → LayerField d m) (b : Point d × Point d → Value m) : Prop where
  smooth : SmoothNear (layerSet col) W
  periodic : ∀ p t, Periodic fun y => W (p, y, t)
  energy : ∀ p ∈ col.region, ∀ i,
    MemLp (fun z : Point d × ℝ => frozenD ν i W (p, z)) 2 ((torus d).prod (volume.restrict (Ioi 0)))
  flux : ∀ z i, Q i z = act (A z.2.1) (fun j => frozenD ν j W z + defect col ε ν j Z' z) i
  equation : ∀ z ∈ layerSet col, 0 < z.2.2 →
    ∑ i, frozenD ν i (Q i) z = -∑ i, defect col ε ν i (Q' i) z
  trace : ∀ p ∈ col.region, ∀ y, W (p, y, 0) = h (p, y)
  tail : ∀ p ∈ col.region, ∀ θ, Tendsto (fun t : ℝ => W (p, θ - t • ν, t)) atTop (𝓝 (b (p, θ)))
  remainder : ∀ p y t, Z (p, y, t) = W (p, y, t) - b (p, y + t • ν)

end BoundaryLayers
