/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lip.Energy

/-! Smooth dual tests and a fixed-domain path estimate for PROOF §3.3. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§3.3 and 6.3, used by the Neumann boundary estimate and the far
comparison. The constants depend on Ω, d, m, ell and the fixed profile A.
The sign flag selects div G when true and −div G when false.
The same constant c works on the face and on volume shells. -/
def LipSmoothDipole.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A →
    ∃ ρ K C : ℝ, 0 < ρ ∧ 4 ≤ K ∧ 0 < C ∧
      ∀ (p : Point d) (a ε : ℝ) (G : FluxField d m) (positive : Bool),
        p ∈ closure Ω.interior → 0 < a → a ≤ ρ → 0 < ε →
        ContDiff ℝ ∞ G → tsupport G ⊆ Metric.ball p a → tsupport G ⊆ Ω.interior →
        let F := if positive then fluxDiv G else -(fluxDiv G)
        MemLp G 1 (bulk Ω) ∧
        ∃ (ψ : Field d m) (c : Value m),
          ClassicalNeumann Ω (adjoint (oscillating A ε)) F 0 ψ ∧
          ∀ y ∈ closure Ω.interior, let r := dist p y
            K * a ≤ r →
            ‖ψ y - c‖ ≤ C * r ^ (1 - (d : ℝ)) * normLp 1 (bulk Ω) G ∧
            ‖gradVec ψ y‖ ≤ C * r ^ (-(d : ℝ)) * normLp 1 (bulk Ω) G

/-- PROOF §3.3, used in the compensated scalar-source estimate for weak Neumann
data. The anchor depends only on Ω and the source center. The constants depend
only on Ω and d. The envelope holds throughout the closure away from the source. -/
def LipScalarDecayToAnchor.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ ρ K C : ℝ, 0 < ρ ∧ 4 ≤ K ∧ 0 < C ∧
    ∀ p ∈ closure Ω.interior, ∃ z : Point d, z ∈ Ω.interior ∧ 2 * K * ρ ≤ dist p z ∧
      ∀ {m : ℕ} (a M : ℝ) (u : Field d m), 0 < a → a ≤ ρ → 0 ≤ M →
        SmoothNear (closure Ω.interior \ Metric.closedBall p a) u →
        (∀ y ∈ closure Ω.interior, 4 * a ≤ dist p y →
          ‖gradVec u y‖ ≤ M * (dist p y) ^ (1 - (d : ℝ))) →
        ∀ y ∈ closure Ω.interior, let r := dist p y
          K * a ≤ r →
          ‖u y - u z‖ ≤ C * M *
            (if d = 2 then 1 + Real.log (2 + r⁻¹) else 1 + r ^ (2 - (d : ℝ)))

end BoundaryLayers
