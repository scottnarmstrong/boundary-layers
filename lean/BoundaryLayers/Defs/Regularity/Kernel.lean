/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.BoundaryNorms
public import BoundaryLayers.Defs.Phase.Spectrum
public import BoundaryLayers.Defs.Regularity.Sphere
public import BoundaryLayers.Defs.Regularity.Spaces

/-! The kernels of the homogenized data as functions of the normal and of the phase, and the data in local coordinates
of the boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {D d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The function on the torus with the Fourier coefficients `x`. -/
def phaseSynthesis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (x : PhaseSeq d F) (y : Point d) : F :=
  ∑' k, Complex.exp ((inner ℝ (phaseFreq k) y : ℝ) * Complex.I) • x k

/-- The kernel `K n y`, for unit vectors `n` and phases `y`, is the sum of the smooth function `K₀` and of the cones
with profiles `B k` at the rational directions `k`. All functions are smooth in all variables and periodic in the phase,
and the profiles decrease faster than every power `N` of the height. The number `C j N` bounds the derivatives of order
`j`. -/
structure KernelSeries (C : ℕ → ℕ → ℝ) (e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1))
    (K₀ : Point (D + 1) × Point (D + 1) → W) (B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W)
    (K : Point (D + 1) → Point (D + 1) → W) : Prop where
  smooth : ContDiffOn ℝ ∞ K₀ (shell (D + 1) ×ˢ univ)
  bound : ∀ j, ∀ z ∈ shell (D + 1) ×ˢ univ, ‖iteratedFDeriv ℝ j K₀ z‖ ≤ C j 0
  periodic : ∀ x, Periodic fun y => K₀ (x, y)
  profile : ∀ k, PrimitiveVector k → ContDiffOn ℝ ∞ (B k) (polarDomain (Point D) ×ˢ univ)
  profile_bound : ∀ k, PrimitiveVector k → ∀ j N, ∀ z ∈ polarDomain (Point D) ×ˢ univ,
    ‖iteratedFDeriv ℝ j (B k) z‖ ≤ C j N * (‖lattice k‖ ^ N)⁻¹
  profile_periodic : ∀ k z, Periodic fun y => B k (z, y)
  support : ∀ k, PrimitiveVector k → ∀ z ∈ polarDomain (Point D), 1 / 2 ≤ z.1 → ∀ y, B k (z, y) = 0
  hasSum : ∀ x, ‖x‖ = 1 → ∀ y, HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
    capCone (direction k.1) (e k.1) (fun z => B k.1 (z, y)) x) (K x y - K₀ (x, y))

/-- The matrix kernel `K` applied to the datum `g` at the boundary point `x` with normal `n`, averaged over the
phase. -/
def kernelMean {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (K : Point d → Point d → Vec (ι₁ × ι₂))
    (g : BoundaryInput d ι₂) (n x : Point d) : Vec ι₁ :=
  vec fun i => average fun y => ∑ j, K n y (i, j) * g (x, y) j

/-- Smooth local coordinates `ψ` on the open set `U` for the boundary of the domain. -/
structure BoundaryChart (Ω : Domain d) (U : Set (Point D)) (ψ : Point D → Point d) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ ψ U
  mapsTo : ∀ y ∈ U, ψ y ∈ boundary Ω
  injOn : InjOn ψ U
  immersion : ∀ y ∈ U, Function.Injective (fderiv ℝ ψ y)

/-- The norm `C^j L^2` of the datum in local coordinates, over the set `S`: the slow derivatives through order `j`, in
`L^2` with respect to the phase. -/
def chartNorm {ι : Type} [Fintype ι] (ψ : Point D → Point d) (S : Set (Point D)) (g : BoundaryInput d ι) (j : ℕ) : ℝ :=
  ⨆ y : S, ∑ i ∈ Finset.range (j + 1), √(∫ θ, ‖iteratedFDeriv ℝ i (fun z => g (ψ z, θ)) y.1‖ ^ 2 ∂torus d)

end BoundaryLayers
