/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Energy

/-! Smooth recovery and testing of cylindrical gradients. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace BoundaryLayers

/-- PROOF §§7.1 and 7.4. The gradient closure preserves projected curl, zero
mean of the horizontal projection, and zero horizontal Dirichlet trace. -/
def LiftProjectedStructure.Stmt : Prop :=
  ∀ (d m : ℕ) (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
    ∀ F : Fin d → LiftFunction d m, LiftFluxData F →
    ∀ hF : MemLp (liftStack F) 2 (cylinderMeasure d),
      hF.toLp (liftStack F) ∈ liftEnergySpace bc n →
      (∀ i j θ t, 0 ≤ t →
        liftDeriv n i (F j) (θ, t) = liftDeriv n j (F i) (θ, t)) ∧
      (∀ i t, 0 ≤ t → average (fun θ => ∑ j, project n (basis i) j • F j (θ, t)) = 0) ∧
      (bc = .dirichlet →
        ∀ i θ, (∑ j, project n (basis i) j • F j (θ, 0)) = 0)

/-- PROOF §7.1. Recover a potential of a smooth projected gradient. Its trace is
zero in D; in N the trace mean is zero and a good normal permits phase inversion. -/
def LiftGradientRecover.Stmt : Prop :=
  ∀ (d m : ℕ) (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
    (bc = .conormal → Diophantine n) →
    ∀ F : Fin d → LiftFunction d m, LiftFluxData F →
    ∀ hF : MemLp (liftStack F) 2 (cylinderMeasure d),
      hF.toLp (liftStack F) ∈ liftEnergySpace bc n →
    ∃ v : LiftFunction d m, LiftClass n v ∧
      (∀ i θ t, 0 ≤ t → liftDeriv n i v (θ, t) = F i (θ, t)) ∧
      Integrable (fun θ => v (θ, 0)) (torus d) ∧
      average (fun θ => v (θ, 0)) = 0 ∧
      (bc = .dirichlet → ∀ θ, v (θ, 0) = 0)

/-- PROOF §§7.1 and 7.4. Integration by parts with the true face retained.
For a smooth gradient representative the energy equation gives the strong flux
equation and, in the conormal case, its matched face condition. -/
def LiftEnergyStrong.Stmt : Prop :=
  ∀ (d m : ℕ) (bc : BoundaryCondition) (A : Coeff d m) (n : Point d),
    SmoothCoefficients A → ‖n‖ = 1 →
    ∀ (G F : Fin d → LiftFunction d m), LiftFluxData G → LiftFluxData F →
    ∀ (hG : MemLp (liftStack G) 2 (cylinderMeasure d))
      (hF : MemLp (liftStack F) 2 (cylinderMeasure d)),
    let Q : Fin d → LiftFunction d m := fun i z =>
      vec fun α => liftAct A n (liftStack F) z (i, α) - G i z α
    hF.toLp (liftStack F) ∈ liftEnergySpace bc n →
    (LiftEnergyEq bc A n (hG.toLp (liftStack G)) (hF.toLp (liftStack F)) ↔
      (∀ θ t, 0 < t → (∑ i, liftDeriv n i (Q i) (θ, t)) = 0) ∧
      (bc = .conormal → ∀ θ, (∑ i, n i • Q i (θ, 0)) = 0))

/-- PROOF §§7.1 and 7.4. Finite projected energy and the D trace condition suffice
for testing by vertical cutoffs in the homogeneous gradient space. -/
def LiftEnergyMembership.Stmt : Prop :=
  ∀ (d m : ℕ) (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
    ∀ v : LiftFunction d m, LiftClass n v →
      (bc = .dirichlet → ∀ θ, v (θ, 0) = 0) →
    ∃ h : MemLp (liftStack (fun i => liftDeriv n i v)) 2 (cylinderMeasure d),
      h.toLp (liftStack (fun i => liftDeriv n i v)) ∈ liftEnergySpace bc n

/-- PROOF §§7.1 and 7.4. Two forced solutions with the same data coincide on the
closed cylinder; the normalized mean removes the N additive constant. -/
def LiftForcedUnique.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m) (ℓ : ℝ), SmoothCoefficients A → Elliptic ℓ A →
    ∀ (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
      (bc = .conormal → Diophantine n) →
    ∀ (g : Field d m) (G : Fin d → LiftFunction d m) (u v : LiftFunction d m),
      LiftForced bc A n g G u → LiftForced bc A n g G v → EqOn u v (cylinder d)

/-- PROOF §7.4. A smooth projected energy gradient gives a physical potential on
each closed half-space. The Dirichlet potential vanishes on the physical plane.
No global periodic potential is needed for a resonant conormal direction. -/
def LiftProjectedLeaf.Stmt : Prop :=
  ∀ (d m : ℕ) (bc : BoundaryCondition) (n : Point d), ‖n‖ = 1 →
    ∀ F : Fin d → LiftFunction d m, LiftFluxData F →
    ∀ hF : MemLp (liftStack F) 2 (cylinderMeasure d),
      hF.toLp (liftStack F) ∈ liftEnergySpace bc n →
    ∀ (a : ℝ) (s : Point d),
    ∃ u : Field d m, SmoothNear {x | inner ℝ x n ≤ a} u ∧
      (∀ i x, inner ℝ x n ≤ a →
        let t := a - inner ℝ x n
        derivCoord i u x = F i (x + t • n + s, t)) ∧
      (bc = .dirichlet → ∀ x, inner ℝ x n = a → u x = 0)

end BoundaryLayers
