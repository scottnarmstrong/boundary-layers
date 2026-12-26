/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Solve
public import BoundaryLayers.Defs.Lift.Flux
public import BoundaryLayers.Defs.Main.HigherOrder

/-! Phase Fourier estimates for lifted Neumann flux. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §7, replacing SZ17 L1629–1650. A smooth mean-zero outward datum has
a solenoidal extension for a Diophantine normal. The weighted squared norm costs
`κ^(-σ)`. The factor `C k` depends only on `d,m,σ,k`. The same extension works for
every differentiated bound and has finite unweighted energy of every order. -/
def TorusCylinderFlux.Stmt : Prop :=
  ∀ (d m : ℕ) (σ : ℝ), 0 < σ → σ < 1 →
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ (n : Point d) (κ : ℝ), ‖n‖ = 1 → 0 < κ →
        (∀ z : Fin d → ℤ, z ≠ 0 →
          κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
        ∀ h : Field d m, CellUnknown h →
          ∃ G : Fin d → LiftFunction d m,
            LiftFluxData G ∧
            (∀ θ t, 0 < t → (∑ i, liftDeriv n i (G i) (θ, t)) = 0) ∧
            (∀ θ, (∑ i, n i • G i (θ, 0)) = h θ) ∧
            ∀ (w : List (Fin d)) (B : ℝ), CellJetBound (w.length + d + 3) B h →
              LpBound 2 (liftPowerMeasure d (σ - 1))
                (liftStack (fun i z => cellDerivs w (fun θ => G i (θ, z.2)) z.1))
                (C w.length * κ ^ (-σ / 2) * B)

/-- PROOF §7.3. The projected gradient controls the mean-free phase coefficients
in the negative-order Sobolev norm used in the tail inequality. -/
def TorusTangentialNegativeBound.Stmt : Prop :=
  ∀ (d : ℕ) (n : Point d) (κ : ℝ), ‖n‖ = 1 → 0 < κ →
    (∀ z : Fin d → ℤ, z ≠ 0 →
      κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
    ∀ u : Point d → ℂ, TorusSmooth u →
      let a := fun z => if z = 0 then 0 else ‖cellCoeff u z‖ ^ 2 / cellWeight z ^ 4
      Summable a ∧ (∑' z, a z) ≤ ((2 * Real.pi * κ)⁻¹) ^ 2 *
        ∑ i : Fin d, average (fun θ => ‖fderiv ℝ u θ (project n (basis i))‖ ^ 2)

/-- PROOF §7. Small divisors cost two phase derivatives per inverse projected derivative.
The constant depends only on `d,k`. -/
def TorusTangentialControl.Stmt : Prop :=
  ∀ (d k : ℕ), ∃ C > 0, ∀ (n : Point d) (κ : ℝ),
    ‖n‖ = 1 → 0 < κ →
    (∀ z : Fin d → ℤ, z ≠ 0 →
      κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖project n (lattice z)‖) →
    ∀ u : Point d → ℂ, TorusSmooth u →
    ∀ w : List (Fin d), w.length ≤ k →
      normLp 2 (torus d) (cellDerivs w (fun θ => u θ - average u)) ≤ C / κ *
        ∑ i : Fin d, ∑ a : Fin (k + 2) → Fin d,
          normLp 2 (torus d) (cellDerivs (List.ofFn a)
            (fun θ => fderiv ℝ u θ (project n (basis i))))

/-- SZ16 L736–754 and L2222–2266, PROOF §7. The adjoint Neumann cell datum
is minus the tangential divergence obtained from its skew potential. -/
def CellNeumannLiftDatum.Stmt : Prop :=
  ∀ (d m : ℕ) (A : Coeff d m) (χ χstar : Corrector d m) (H : Tensor d m)
    (Φ : FluxPotential d m), HasCells A χ χstar H →
    HasFluxPotential (adjoint A) (effective (adjoint A) χstar) χstar Φ →
    ∀ (n θ : Point d) k β, neumannLiftDatum A H χstar n k β θ =
      (-1 / 2 : ℝ) • ∑ i, ∑ j, fderiv ℝ (Φ j i k β) θ (tangent n i j)

end BoundaryLayers
