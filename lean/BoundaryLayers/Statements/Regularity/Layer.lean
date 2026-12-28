/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Layer

/-! The evolution of a finite layer is dissipative, and its forward graph depends smoothly on parameters. -/

@[expose] public section

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

/-- The normal component of the flux of a state is its second coordinate, and the energy decreases at the rate of the
energy density. -/
def RegLayerIdentity.Stmt : Prop :=
  ∀ (U W G : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [FiniteDimensional ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [FiniteDimensional ℂ G] (o : LayerOps U W G) (K : ℝ),
    2 ≤ K → o.IsLayer K → ∀ z : U × U,
      ContinuousLinearMap.adjoint o.normal (o.flux z) = o.embed z.2 ∧
      ‖o.gradient z‖ ^ 2 = ‖o.tangent z.1‖ ^ 2 + ‖o.slope z‖ ^ 2 ∧
      (inner ℂ (o.generator z).1 z.2).re + (inner ℂ z.1 (o.generator z).2).re =
        -(inner ℂ (o.gradient z) (o.flux z)).re

/-- If all tangential frequencies are at least `1 / K`, then the evolution of pairs is dissipative, with constants
which are powers of `K`. -/
def RegLayerDissipative.Stmt : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ (U W G : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [FiniteDimensional ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [FiniteDimensional ℂ G] (o : LayerOps U W G) (K : ℝ),
    2 ≤ K → o.IsLayer K → o.Active K → GraphDissipative (K ^ c)⁻¹ (K ^ c) o.generator

/-- The generator of a smooth family of layers is a smooth family, with bounds which are powers of `K`. -/
def RegLayerFamily.Stmt : Prop :=
  ∀ e : ℕ → ℕ, ∃ e' : ℕ → ℕ, ∀ (E U W G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [FiniteDimensional ℂ W]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [FiniteDimensional ℂ G]
    (o : E → LayerOps U W G) (S : Set E) (K : ℝ), 2 ≤ K → IsOpen S → (∀ x ∈ S, (o x).IsLayer K) →
    PowerBound S K e (fun x => (o x).normal) → PowerBound S K e (fun x => (o x).tangent) →
    PowerBound S K e (fun x => (o x).phase) → PowerBound S K e (fun x => (o x).embed) →
    PowerBound S K e (fun x => (o x).coeff) →
    PowerBound S K e' (fun x => (o x).slope) ∧ PowerBound S K e' (fun x => (o x).gradient) ∧
      PowerBound S K e' (fun x => (o x).flux) ∧ PowerBound S K e' (fun x => (o x).generator)

/-- The forward graph of a smooth family of dissipative evolutions is a smooth family, and so is its inverse, with
bounds which are powers of `K`. The bounds hold at the points whose distance from the complement of `S` is at least a
power of `1 / K`. -/
def RegGraphFamily.Stmt : Prop :=
  ∀ e : ℕ → ℕ, ∃ e' : ℕ → ℕ, ∀ (E U : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [FiniteDimensional ℂ U]
    (M : E → U × U →L[ℂ] U × U) (S S' : Set E) (K : ℝ), 2 ≤ K → IsOpen S → IsOpen S' →
    (∀ x ∈ S', Metric.ball x (K ^ e 0)⁻¹ ⊆ S) → PowerBound S K e M → (∀ x ∈ S, GraphDissipative K⁻¹ K (M x)) →
    ∃ X X' : E → U →L[ℂ] U,
      (∀ x ∈ S, GraphInvariant (M x) (X x) ∧ (∀ u, 0 ≤ (inner ℂ u (X x u)).re) ∧
        ∀ u, X' x (X x u) = u ∧ X x (X' x u) = u) ∧
      PowerBound S' K e' X ∧ PowerBound S' K e' X'

end BoundaryLayers
