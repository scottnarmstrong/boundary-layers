/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems
public import BoundaryLayers.Defs.Main.HigherOrder

/-! Energy, cutoff expansion and trace carriers for PROOF §§2.1–2.2 and 3.3. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Smooth representative of the shared variational gradient equation. PROOF §§2–3. -/
def LipEnergy (bc : BoundaryCondition) (D : Set (Point d)) (A : Coeff d m)
    (F : Field d m) (G : FluxField d m) (u : Field d m) : Prop :=
  SmoothNear (closure D) u ∧
    LocalEnergyRepresentative bc D u (gradVec u) ∧
    (∀ φ : Field d m, EnergyTest bc D φ →
      Integrable (fun x => inner ℝ (F x) (φ x)) (volume.restrict D) ∧
      Integrable (fun x => inner ℝ (G x) (gradVec φ x)) (volume.restrict D)) ∧
    EnergyEquation bc D A (volumeLoad D F G) (gradVec u)

/-- A weak energy solution with a smooth representative off a closed source ball.
PROOF §3.3. -/
def LipOffEnergy (bc : BoundaryCondition) (D : Set (Point d)) (p : Point d) (a : ℝ)
    (A : Coeff d m) (ℓ : Field d m → ℝ) (u : Field d m) (W : FluxField d m) : Prop :=
  LocalEnergyRepresentative bc D u W ∧ EnergyEquation bc D A ℓ W ∧
    SmoothNear (closure D \ Metric.closedBall p a) u ∧
    gradVec u =ᵐ[volume.restrict (D \ Metric.closedBall p a)] W

/-- The truncated first-order expansion for a supplied gradient. PROOF §2.1 and §8.1. -/
def lipCellTerm (χ : Corrector d m) (ε : ℝ) (ζ : Point d → ℝ)
    (W : FluxField d m) (x : Point d) : Value m :=
  ε • (ζ x • ∑ k, ∑ β, W x (k, β) • χ k β (ε⁻¹ • x))

/-- Leading oscillatory flux after the cutoff expansion. PROOF §2.2. -/
def lipCellFlux (A : Coeff d m) (H : Tensor d m) (χ : Corrector d m)
    (ε : ℝ) (ζ : Point d → ℝ) (W : FluxField d m) (x : Point d) :
    Vec (Fin d × Fin m) :=
  vec fun (i, α) => ζ x * ∑ k, ∑ β,
    W x (k, β) * fluxDefect A H χ i k β (ε⁻¹ • x) α

/-- The L² trace obtained as the limit of smooth approximants in bulk H¹.
The caller specifies the bulk patch, the closure-side smoothness set and the
surface measure being restricted. PROOF §§3.3 and 6.2. -/
def LipTrace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S U : Set (Point d)) (σ : Measure (Point d)) (u t : Point d → E) : Prop :=
  closure U ⊆ S ∧ MemLp u 2 (volume.restrict U) ∧ MemLp t 2 σ ∧
  ∃ v : ℕ → Point d → E,
    (∀ j, SmoothNear S (v j) ∧ MemLp (v j - u) 2 (volume.restrict U) ∧
      MemLp (v j - t) 2 σ ∧ MemLp (fderiv ℝ (v j)) 2 (volume.restrict U)) ∧
    Tendsto (fun j => normLp 2 (volume.restrict U) (v j - u)) atTop (𝓝 0) ∧
    Tendsto (fun j => normLp 2 σ (v j - t)) atTop (𝓝 0) ∧
    ∀ b > (0 : ℝ), ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      normLp 2 (volume.restrict U) (fderiv ℝ (v i) - fderiv ℝ (v j)) < b

end BoundaryLayers
