/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.Equiv

/-! The evolution of a finite layer in abstract form. The three spaces are those of the active potentials, of the
normal derivatives in all retained modes, and of the gradients. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

variable {U W G : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The operators of a finite layer: `normal W = n ⊗ W`, `tangent u = i b ⊗ u`, `phase u = i a u`, the inclusion
of the active modes, and the compressed multiplication by the coefficient. -/
structure LayerOps (U W G : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  normal : W →L[ℂ] G
  tangent : U →L[ℂ] G
  phase : U →L[ℂ] U
  embed : U →L[ℂ] W
  coeff : G →L[ℂ] G

namespace LayerOps

variable (o : LayerOps U W G)

/-- The normal block of the coefficient, on all retained modes. -/
def block : W →L[ℂ] W := (ContinuousLinearMap.adjoint o.normal).comp (o.coeff.comp o.normal)

/-- The normal derivative, in the moving phase, of a state with potential `u` and flux `h`. -/
def slope : U × U →L[ℂ] W := (ContinuousLinearMap.inverse o.block).comp
  (((ContinuousLinearMap.adjoint o.normal).comp (o.coeff.comp o.tangent)).comp (ContinuousLinearMap.fst ℂ U U) -
    o.embed.comp (ContinuousLinearMap.snd ℂ U U))

/-- The gradient of a state. -/
def gradient : U × U →L[ℂ] G :=
  o.tangent.comp (ContinuousLinearMap.fst ℂ U U) - o.normal.comp o.slope

/-- The flux of a state. -/
def flux : U × U →L[ℂ] G := o.coeff.comp o.gradient

/-- The evolution `u' = i a u + W`, `h' = i a h + i b · Q` in the depth. -/
def generator : U × U →L[ℂ] U × U :=
  ContinuousLinearMap.prod
    (o.phase.comp (ContinuousLinearMap.fst ℂ U U) + (ContinuousLinearMap.adjoint o.embed).comp o.slope)
    (o.phase.comp (ContinuousLinearMap.snd ℂ U U) - (ContinuousLinearMap.adjoint o.tangent).comp o.flux)

/-- The algebraic properties of the operators, without a lower bound for the tangential frequencies. -/
structure IsLayer (K : ℝ) : Prop where
  normal_norm : ∀ w, ‖o.normal w‖ = ‖w‖
  embed_norm : ∀ u, ‖o.embed u‖ = ‖u‖
  orthogonal : ∀ w u, inner ℂ (o.normal w) (o.tangent u) = 0
  skew : ∀ u v, inner ℂ (o.phase u) v = -inner ℂ u (o.phase v)
  phase_le : ‖o.phase‖ ≤ K
  tangent_le : ‖o.tangent‖ ≤ K
  coeff_le : ‖o.coeff‖ ≤ K
  accretive : ∀ g, K⁻¹ * ‖g‖ ^ 2 ≤ (inner ℂ g (o.coeff g)).re

/-- All tangential frequencies are at least `1 / K`. -/
def Active (K : ℝ) : Prop := ∀ u, K⁻¹ * ‖u‖ ≤ ‖o.tangent u‖

end LayerOps

end BoundaryLayers
