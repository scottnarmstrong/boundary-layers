/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Structure
public import BoundaryLayers.Defs.Regularity.Tail
public import BoundaryLayers.Defs.Lift.Boundary
public import BoundaryLayers.Defs.Cell.Torus

/-! The two problems behind a kink at a point with rational normal `ν`. The first is the layer at `ν` itself: far from
the boundary its solution depends on the position of the boundary only, and its total current is a function of this
position. If the normal is close to `ν`, the position varies slowly along the boundary, and the second problem is the
homogenized equation in the half-space with these slowly varying boundary values or fluxes. -/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- A smooth periodic function of the phase which depends only on the position `ν · θ` of the boundary. -/
def PlaneFunction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ν : Point d) (φ : Point d → F) : Prop :=
  TorusSmooth φ ∧ ∀ θ θ', inner ℝ ν θ = inner ℝ ν θ' → φ θ = φ θ'

/-- `φ` is the limit, far from the boundary, of the layer with normal `ν` and boundary values `f`. -/
def LayerLimit (A : Coeff d m) (ν : Point d) (f φ : Field d m) : Prop :=
  PlaneFunction ν φ ∧ ∃ v, DirichletLift A ν f v ∧ ∀ θ, Tendsto (fun t => v (θ, t)) atTop (𝓝 (φ θ))

/-- The field `∑ T_ij w_ij`, whose divergence is the prescribed flux `∑ T_ij · ∇ w_ij`. -/
def boundaryCurrent (ν : Point d) (w : Fin d → Fin d → Field d m) (θ : Point d) : Vec (Fin d × Fin m) :=
  vec fun a => ∑ i, ∑ j, tangent ν i j a.1 * w i j θ a.2

/-- `J` is the total current along the boundary in the layer with normal `ν` and prescribed flux `∑ T_ij · ∇ w_ij`:
the field `∑ T_ij w_ij` on the boundary plus the flux integrated over the depth, averaged over each plane. -/
def LayerCurrent (A : Coeff d m) (ν : Point d) (w : Fin d → Fin d → Field d m) (J : Point d → Vec (Fin d × Fin m)) :
    Prop :=
  PlaneFunction ν J ∧ ∃ v, NeumannLift A ν (liftTangentDatum ν w) v ∧
    (∀ θ i, IntegrableOn (fun t => liftFlux A ν v i (θ, t)) (Ioi 0)) ∧
    ∀ ψ : Point d → ℝ, PlaneFunction ν ψ →
      average (fun θ => ψ θ • J θ) = average fun θ => ψ θ • (boundaryCurrent ν w θ +
        vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A ν v a.1 (θ, t) a.2)

/-- A bounded solution of the homogenized equation in the half-space with outer normal `ν = direction k` which varies
only in the depth and in the direction `ω`, with the period of the position along `ω`. -/
structure SlowSolution (H : Tensor d m) (k : Fin d → ℤ) (ω : Point d) (w : Field d m) : Prop where
  smooth : SmoothNear {x | inner ℝ (direction k) x ≤ 0} w
  bounded : ∃ C, ∀ x, inner ℝ (direction k) x ≤ 0 → ‖w x‖ ≤ C
  equation : ∀ x, inner ℝ (direction k) x < 0 → ellipticOp (fun _ => H) w x = 0
  invariant : ∀ x z, inner ℝ (direction k) x ≤ 0 → inner ℝ (direction k) z = 0 → inner ℝ ω z = 0 → w (x + z) = w x
  periodic : ∀ x, inner ℝ (direction k) x ≤ 0 → w (x + ‖lattice k‖⁻¹ • ω) = w x

/-- The value of a function of the position at the boundary point `x`, when the position is `-x · ω`. -/
def slowValue {F : Type*} (ν ω : Point d) (φ : Point d → F) (x : Point d) : F := φ (-(inner ℝ ω x) • ν)

/-- The divergence along the boundary of the slowly varying current `J`. -/
def slowFlux (ν ω : Point d) (J : Point d → Vec (Fin d × Fin m)) (x : Point d) : Value m :=
  vec fun α => ∑ i, ω i * fderiv ℝ (fun y => slowValue ν ω J y (i, α)) x ω

/-- The mean over one period in the direction `ω`. -/
def slowMean (k : Fin d → ℤ) (ω : Point d) (F : Point d → ℝ) : ℝ :=
  ‖lattice k‖ * ∫ s in (0 : ℝ)..‖lattice k‖⁻¹, F (s • ω)

/-- `N` is the mean energy, per unit area of the boundary, of the solution of the homogenized equation with the boundary
values `φ`, tested with the boundary values `ψ`. -/
def ValueEnergy (H : Tensor d m) (k : Fin d → ℤ) (φ ψ : Field d m) (ω : Point d) (N : ℝ) : Prop :=
  ∃ w, SlowSolution H k ω w ∧ (∀ x, inner ℝ (direction k) x = 0 → w x = slowValue (direction k) ω φ x) ∧
    N = slowMean k ω fun x => inner ℝ (slowValue (direction k) ω ψ x) (conormal (fun _ => H) (direction k) w x)

/-- The same for the solution whose flux through the boundary is the divergence of the current `J`, tested with the
current `J'`. -/
def FluxEnergy (H : Tensor d m) (k : Fin d → ℤ) (J J' : Point d → Vec (Fin d × Fin m)) (ω : Point d) (N : ℝ) : Prop :=
  ∃ w, SlowSolution H k ω w ∧
    (∀ x, inner ℝ (direction k) x = 0 → conormal (fun _ => H) (direction k) w x = slowFlux (direction k) ω J x) ∧
    N = slowMean k ω fun x => inner ℝ (slowFlux (direction k) ω J' x) (w x)

/-- The function `v` on the boundary has at the point `x₀` with rational normal `direction k` the first-order expansion
`v x₀ + ρ (L ω + E ω)` with a linear function `L`, where `√(1 - ρ²) ν + ρ ω` is the normal at the point `x`. So `v` is
differentiable at `x₀` if and only if `E` is a linear function of `ω`. -/
def ConeExpansion {ι : Type*} [Fintype ι] (Ω : Domain d) (v : Point d → Vec ι) (k : Fin d → ℤ) (x₀ : Point d)
    (E : Point d → Vec ι) : Prop :=
  (∃ (L : Point d →L[ℝ] Vec ι) (C : ℝ), ∀ ω r, ∀ x ∈ boundary Ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → 0 < r →
    r ≤ 1 / 2 → Ω.normal x = nearPoint (direction k) ω r → ‖v x - v x₀ - r • (L ω + E ω)‖ ≤ C * r ^ 2) ∧
  (DifferentiableWithinAt ℝ v (boundary Ω) x₀ ↔
    ∃ L : Point d →L[ℝ] Vec ι, ∀ ω, ‖ω‖ = 1 → inner ℝ (direction k) ω = 0 → E ω = L ω)

end BoundaryLayers
