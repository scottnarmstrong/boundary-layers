/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Regularity
public import Mathlib.Topology.Algebra.Module.Determinant

/-! Shared coordinates for PROOF §§1.1 and 1.3. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The open two-sided strip of the frontier. It is empty in full space. PROOF §1.1. -/
def signedCollar (D : Set (Point d)) (ρ : ℝ) : Set (Point d) :=
  {x | Metric.infEDist x (frontier D) < ENNReal.ofReal ρ}

/-- Apply the inverse chart derivative in the spatial slot of a flux.
The square of the chart scale comes from normalization of the equation. PROOF §1.3. -/
def patchPullFlux (a : ℝ) (Φ Ψ : Point d → Point d) (G : FluxField d m) : FluxField d m :=
  fun z => vec fun (i, α) =>
    a ^ 2 * ∑ j, derivCoord j Ψ (Φ z) i * G (Φ z) (j, α)

/-- Transform the two spatial slots of the tensor. PROOF §1.3. -/
def patchPullCoeff (a : ℝ) (Φ Ψ : Point d → Point d) (A : Coeff d m) : Coeff d m :=
  fun z i j => Matrix.of fun α β =>
    a ^ 2 * ∑ k, ∑ l, derivCoord k Ψ (Φ z) i * A (Φ z) k l α β * derivCoord l Ψ (Φ z) j

/-- Pull a gradient back by the transpose of the chart derivative. PROOF §1.3. -/
def patchPullGradient (Φ : Point d → Point d) (W : FluxField d m) : FluxField d m :=
  fun z => vec fun (i, α) => ∑ j, derivCoord i Φ z j * W (Φ z) (j, α)

end BoundaryLayers
