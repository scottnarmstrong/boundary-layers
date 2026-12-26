/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Comparator.SZ16.SolutionBasic
import BoundaryLayers.Proofs.Main.Higher.Assembly
import BoundaryLayers.Proofs.Main.Rates.Assembly

/-!
The proofs, from the theorems of the library. The definitions of `SolutionBasic.lean` unfold to those of the library,
except that `Domain` is a structure of its own; `toLibrary` carries a domain over, field by field.
-/

namespace BoundaryLayersComparator

/-- The same domain, as a domain of the library. -/
def toLibrary {d : ℕ} (Ω : Domain d) : BoundaryLayers.Domain d where
  interior := Ω.interior
  nonempty := Ω.nonempty
  bounded := Ω.bounded
  convex := Ω.convex
  normal := Ω.normal
  smoothNormal := Ω.smoothNormal
  definingFunction := Ω.definingFunction
  uniformConvexity := Ω.uniformConvexity

public theorem SZ16.Theorem12.proof : SZ16.Theorem12.Stmt := fun d hd =>
  let ⟨k, hk, h⟩ := BoundaryLayers.SZ16.Theorem12.proof d hd
  ⟨k, hk, fun m hm => ⟨fun Ω => (h m hm).1 (toLibrary Ω), fun h2 Ω => (h m hm).2.1 h2 (toLibrary Ω),
    fun Ω => (h m hm).2.2 (toLibrary Ω)⟩⟩

public theorem SZ16.Theorem11.proof : SZ16.Theorem11.Stmt := fun d hd =>
  let ⟨k, hk, h⟩ := BoundaryLayers.SZ16.Theorem11.proof d hd
  ⟨k, hk, fun m hm => ⟨fun Ω => (h m hm).1 (toLibrary Ω), fun Ω => (h m hm).2 (toLibrary Ω)⟩⟩

public theorem SZ16.Theorem11Compatible.proof : SZ16.Theorem11Compatible.Stmt :=
  fun d m hd hm Ω => BoundaryLayers.SZ16.Theorem11Compatible.proof d m hd hm (toLibrary Ω)

public theorem SZ16.Theorem91.proof : SZ16.Theorem91.Stmt :=
  fun d m hd hm Ω => BoundaryLayers.SZ16.Theorem91.proof d m hd hm (toLibrary Ω)

end BoundaryLayersComparator
