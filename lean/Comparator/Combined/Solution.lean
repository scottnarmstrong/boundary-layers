/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Comparator.Combined.SolutionBasic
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

public theorem Combined.DirichletRate.proof : Combined.DirichletRate.Stmt :=
  fun d m hd hm Ω => BoundaryLayers.Combined.DirichletRate.proof d m hd hm (toLibrary Ω)

public theorem Combined.NeumannRate.proof : Combined.NeumannRate.Stmt :=
  fun d m hd hm Ω => BoundaryLayers.Combined.NeumannRate.proof d m hd hm (toLibrary Ω)

end BoundaryLayersComparator
