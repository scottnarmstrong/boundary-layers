/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Layers

/-! The duality identities for the two effective data. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

/-- PROOF §§6.4–6.5, AKMP L1030–1043 and L1598–1605. The average of the
un-normalized microscopic Dirichlet pairing equals the homogenized adjoint pairing.
The microscopic factor is the inside planar conormal from BdryFlatDirichletFactor. -/
def DataDirichletPairing.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (V : CylinderCorrector d m) (n : Point d) (g : Field d m) (b : Value m),
    DirichletLayers A χstar n V → IsUnit (normalBlock H n).det →
    Integrable (dirichletIntegrand A H χstar V n g) (torus d) →
    let Q := fun θ => normalBlock (adjoint A θ) n * normalSlope χstar V n θ
    let K := fun θ => vec ((Q θ).transpose.mulVec fun β => g θ β)
    let h := fun θ => inner ℝ (g θ) (vec ((Q θ).mulVec fun β => b β))
    Integrable K (torus d) ∧
    vec ((normalBlock H n).mulVec
      (fun β => average (dirichletIntegrand A H χstar V n g) β)) = average K ∧
    Integrable h (torus d) ∧ average h =
      inner ℝ (average (dirichletIntegrand A H χstar V n g))
        (vec ((normalBlock (adjoint (fun _ => H) n) n).mulVec fun β => b β))

/-- PROOF §§6.4–6.5, SZ16 L2351–2407. The zero adjoint conormal turns the bulk
coordinate pairing into the tangential one. The premiss is the conormal of the
actual smooth adjoint test with coordinate derivatives X. -/
def DataNeumannPairing.Stmt : Prop :=
  ∀ {d m : ℕ} (H : Tensor d m) (n : Point d) (X M : Fin d → Value m),
    ‖n‖ = 1 → IsUnit (normalBlock H n).det →
    (∀ k, (∑ j, n j • vec ((neumannPrefactor H n j).mulVec fun β => M k β)) = M k) ∧
    ((∑ i, ∑ j, n i • vec ((H j i).transpose.mulVec fun β => X j β)) = 0 →
      (∑ k, inner ℝ (M k) (X k)) =
        ∑ j, ∑ k, inner ℝ (vec ((neumannPrefactor H n j).mulVec fun β => M k β))
          (n j • X k - n k • X j))

/-- PROOF §§6.4–6.5, SZ16 L2313–2331. Read the averaged Neumann pairing by
moving the sum of the adjoint-test columns outside the torus integral. -/
def DataNeumannAverage.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (V : CylinderCorrector d m) (n : Point d)
    (g : Point d → Vec (NeumannIndex d m)) (X : Fin d → Value m),
    IsCorrector (adjoint A) χstar → NeumannLayers A H χstar n V →
    (∀ k, Integrable (neumannMeanIntegrand χstar V n g k) (torus d)) →
    let h := fun θ => inner ℝ (g θ) (vec fun (i, j, α) =>
      ∑ k, ∑ β, X k β *
        (fderiv ℝ (fun y => affine k β y + χstar k β y + V k β (y, 0))
          θ (tangent n i j)) α)
    Integrable h (torus d) ∧ average h =
      ∑ k, inner ℝ (average (neumannMeanIntegrand χstar V n g k)) (X k)

end BoundaryLayers
