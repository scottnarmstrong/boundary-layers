/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Carriers for the fixed-scale regularity proofs in PROOF §1.3. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Weak coordinate jets through order `k`. A word of coordinate indices lists
successive derivatives, with the newest index at the head. PROOF §1.3. -/
def HasWeakJet (k : ℕ) (U : Set (Point d)) (u : Field d m)
    (J : List (Fin d) → Field d m) : Prop :=
  J [] =ᵐ[volume.restrict U] u ∧
  (∀ w : List (Fin d), w.length ≤ k → MemLp (J w) 2 (volume.restrict U)) ∧
  ∀ w : List (Fin d), w.length < k →
    HasWeakGradientOn U (J w) (fun x => vec fun (i, α) => J (i :: w) x α)

/-- Derivative of the entire flux in coordinate `a`, supplied row by row.
PROOF §1.3. -/
def fluxPartial (DG : Fin d → FluxField d m) (a : Fin d) (x : Point d) :
    Vec (Fin d × Fin m) :=
  vec fun (i, α) => DG i x (a, α)

/-- Entrywise coordinate derivative of the coefficient. PROOF §1.3. -/
def coeffPartial (A : Coeff d m) (a : Fin d) : Coeff d m :=
  fun x i j => Matrix.of fun α β => derivCoord a (fun y => A y i j α β) x

/-- Flat region used inside regularity proofs. The boundary coordinate is last.
PROOF §1.3. -/
def flatRegion (q : ℕ) (interiorPatch : Bool) : Set (Point (q + 1)) :=
  if interiorPatch then univ else {x | 0 < x (Fin.last q)}

/-- Whether a coordinate difference preserves the flat region. PROOF §1.3. -/
def FlatShift (q : ℕ) (interiorPatch : Bool) (a : Fin (q + 1)) : Prop :=
  interiorPatch = true ∨ a ≠ Fin.last q

end BoundaryLayers
