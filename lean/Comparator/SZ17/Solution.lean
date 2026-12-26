/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Comparator.SZ17.SolutionBasic
import BoundaryLayers.Proofs.Main.Data.Assembly
import BoundaryLayers.Proofs.Main.Holder.Assembly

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

public theorem SZ17.Theorem11.proof : SZ17.Theorem11.Stmt :=
  ⟨fun d p hd hp =>
    let ⟨k, hk, h⟩ := BoundaryLayers.SZ17.Theorem11.proof.1 d p hd hp
    ⟨k, hk, fun m hm Ω => h m hm (toLibrary Ω)⟩,
    fun d m hd hm Ω => BoundaryLayers.SZ17.Theorem11.proof.2 d m hd hm (toLibrary Ω)⟩

public theorem SZ17.Theorem12.proof : SZ17.Theorem12.Stmt :=
  ⟨fun d p hd hp =>
    let ⟨k, hk, h⟩ := BoundaryLayers.SZ17.Theorem12.proof.1 d p hd hp
    ⟨k, hk, fun m hm Ω => h m hm (toLibrary Ω)⟩,
    fun d m hd hm Ω => BoundaryLayers.SZ17.Theorem12.proof.2 d m hd hm (toLibrary Ω)⟩

public theorem SZ17.HolderDirichlet.proof : SZ17.HolderDirichlet.Stmt :=
  fun d m hd hm Ω => BoundaryLayers.SZ17.HolderDirichlet.proof d m hd hm (toLibrary Ω)

public theorem SZ17.HolderNeumann.proof : SZ17.HolderNeumann.Stmt :=
  fun d m hd hm Ω => BoundaryLayers.SZ17.HolderNeumann.proof d m hd hm (toLibrary Ω)

end BoundaryLayersComparator
