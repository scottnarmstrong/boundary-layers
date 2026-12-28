/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Geometry
public import BoundaryLayers.Proofs.Regularity.Series.Poles
public import BoundaryLayers.Proofs.Regularity.Series.CapGeometry

/-! The rational centers lying in a compact subchart for the local form. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

/-- The primitive directions realized by the normal on the compact subchart. -/
@[expose] public def CenterIndex (n : Point D → Point (D + 1)) (T : Set (Point D)) :=
  {k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} // direction k.1 ∈ n '' T}

/-- The chart coordinate with the indicated primitive normal. -/
@[expose] public def center {n : Point D → Point (D + 1)} {T : Set (Point D)} (i : CenterIndex n T) :
    Point D := Classical.choose i.property

public theorem center_mem {n : Point D → Point (D + 1)} {T : Set (Point D)}
    (i : CenterIndex n T) : center i ∈ T := (Classical.choose_spec i.property).1

public theorem center_normal {n : Point D → Point (D + 1)} {T : Set (Point D)}
    (i : CenterIndex n T) : n (center i) = direction i.1.1 := (Classical.choose_spec i.property).2

public theorem center_injective {n : Point D → Point (D + 1)} {T : Set (Point D)} :
    Function.Injective (center (n := n) (T := T)) := by
  intro i j h
  apply Subtype.ext
  apply Subtype.ext
  exact Series.primitive_direction_injective i.1.2 j.1.2
    (calc
      direction i.1.1 = n (center i) := (center_normal i).symm
      _ = n (center j) := congrArg n h
      _ = direction j.1.1 := center_normal j)

/-- A primitive direction without a center in the chosen subchart is uniformly far from the support normals. -/
public theorem no_center_gap {n : Point D → Point (D + 1)} {S T : Set (Point D)} {δ : ℝ}
    (hnear : ∀ x ∈ S, ∀ ν : Point (D + 1), ‖ν‖ = 1 → ‖ν - n x‖ < δ → ν ∈ n '' T)
    {k : Fin (D + 1) → ℤ} (hk : PrimitiveVector k) (hkT : direction k ∉ n '' T)
    {x : Point D} (hx : x ∈ S) : δ ≤ ‖direction k - n x‖ :=
  le_of_not_gt fun h => hkT (hnear x hx _ (Series.norm_direction hk) h)

end BoundaryLayers.LocalForm
