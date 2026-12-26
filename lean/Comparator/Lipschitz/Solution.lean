/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Comparator.Lipschitz.SolutionBasic
import BoundaryLayers.Proofs.Main.Lipschitz.Assembly
import BoundaryLayers.Proofs.Main.Sharp.Assembly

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

/-- The same domain, as a domain of the comparator. -/
def fromLibrary {d : ℕ} (Ω : BoundaryLayers.Domain d) : Domain d where
  interior := Ω.interior
  nonempty := Ω.nonempty
  bounded := Ω.bounded
  convex := Ω.convex
  normal := Ω.normal
  smoothNormal := Ω.smoothNormal
  definingFunction := Ω.definingFunction
  uniformConvexity := Ω.uniformConvexity

public theorem Lipschitz.Dirichlet.proof : Lipschitz.Dirichlet.Stmt :=
  fun d hd =>
    let ⟨k, h⟩ := BoundaryLayers.Lipschitz.Dirichlet.proof d hd
    ⟨k, fun m hm Ω => h m hm (toLibrary Ω)⟩

public theorem Lipschitz.Neumann.proof : Lipschitz.Neumann.Stmt :=
  fun d hd =>
    let ⟨k, h⟩ := BoundaryLayers.Lipschitz.Neumann.proof d hd
    ⟨k, fun m hm Ω => h m hm (toLibrary Ω)⟩

public theorem Lipschitz.Sharp.proof : Lipschitz.Sharp.Stmt :=
  fun d hd =>
    let ⟨⟨Ω, hΩ⟩, h⟩ := BoundaryLayers.Lipschitz.Sharp.proof d hd
    ⟨⟨fromLibrary Ω, hΩ⟩, fun Ω hΩ => h (toLibrary Ω) hΩ⟩

end BoundaryLayersComparator
