/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Flux
public import BoundaryLayers.Defs.Cell.Torus
public import BoundaryLayers.Defs.Found.Problems

/-! Projected gradients, forcing, and physical evaluation on the shared cylinder. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The shifted tensor on the unrotated spatial slots of a lifted gradient. PROOF §7.1. -/
def liftAct (A : Coeff d m) (n : Point d)
    (W : Point d × ℝ → Vec (Fin d × Fin m)) (z : Point d × ℝ) : Vec (Fin d × Fin m) :=
  actOnGradient A (fun _ => W z) (z.1 - z.2 • n)

/-- A smooth forced problem, with sign convention `-div F = -div G`.
The load is smooth on the closed cylinder. In the natural case the outward flux of
`F - G` is zero. PROOF §§7.1, 7.4–7.5. -/
def LiftForced (bc : BoundaryCondition) (A : Coeff d m) (n : Point d)
    (g : Field d m) (G : Fin d → LiftFunction d m) (v : LiftFunction d m) : Prop :=
  LiftFluxData G ∧ LiftClass n v ∧
    (∀ θ t, 0 < t →
      (∑ i, liftDeriv n i (fun z => liftFlux A n v i z - G i z) (θ, t)) = 0) ∧
    match bc with
    | .dirichlet => ∀ θ, v (θ, 0) = g θ
    | .conormal => Integrable (fun θ => v (θ, 0)) (torus d) ∧
      average (fun θ => v (θ, 0)) = 0 ∧
      ∀ θ, (∑ i, n i • (liftFlux A n v i (θ, 0) - G i (θ, 0))) = 0

/-- Projected derivative jet measured on the unweighted half-cylinder. PROOF §§7.1, 7.3. -/
def liftGradJet (n : Point d) (v : LiftFunction d m) (r : ℕ) : ℝ :=
  ∑ i, ∑ j : Fin (r + 1),
    normLp 2 (cylinderMeasure d) (iteratedFDeriv ℝ j.val (liftDeriv n i v))

/-- The phase-dependent physical realization; positive `t` points inward. PROOF §§6.3, 7.2. -/
def liftLeaf (n : Point d) (a : ℝ) (s : Point d) (v : LiftFunction d m) : Field d m :=
  fun x =>
    let t := a - inner ℝ x n
    v (x + t • n + s, t)

end BoundaryLayers
