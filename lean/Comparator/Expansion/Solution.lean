/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Comparator.Expansion.SolutionBasic
import BoundaryLayers.Proofs.Expansion.Assembly

/-!
The proofs, from the theorems of the library. The definitions of `SolutionBasic.lean` unfold to those of the library,
except that the structures are types of their own; `toLibrary...` and `fromLibrary...` carry them over, field by field.
-/

namespace BoundaryLayersComparator

/-! ### Domains, normal coordinates and solutions -/

/-- The same domain, as a domain of the library. -/
def toLibraryDomain {d : ℕ} (Ω : SmoothDomain d) : BoundaryLayers.SmoothDomain d where
  interior := Ω.interior
  nonempty := Ω.nonempty
  bounded := Ω.bounded
  normal := Ω.normal
  definingFunction := Ω.definingFunction

/-- The same domain, as a domain of the comparator. -/
def fromLibraryDomain {d : ℕ} (Ω : BoundaryLayers.SmoothDomain d) : SmoothDomain d where
  interior := Ω.interior
  nonempty := Ω.nonempty
  bounded := Ω.bounded
  normal := Ω.normal
  definingFunction := Ω.definingFunction

/-- The same normal coordinates, in the library. -/
def toLibraryCollar {d : ℕ} {Ω : SmoothDomain d} (col : Collar Ω) :
    BoundaryLayers.Collar (toLibraryDomain Ω) where
  radius := col.radius
  radius_pos := col.radius_pos
  foot := col.foot
  depth := col.depth
  smooth := col.smooth
  coordinates := col.coordinates
  inverse := col.inverse
  ζ := col.ζ
  κ := col.κ
  η := col.η
  smooth_cutoffs := col.smooth_cutoffs
  ζ_spec := col.ζ_spec
  κ_spec := col.κ_spec
  η_spec := col.η_spec

/-- The same normal coordinates, in the comparator. -/
def fromLibraryCollar {d : ℕ} {Ω : SmoothDomain d} (col : BoundaryLayers.Collar (toLibraryDomain Ω)) :
    Collar Ω where
  radius := col.radius
  radius_pos := col.radius_pos
  foot := col.foot
  depth := col.depth
  smooth := col.smooth
  coordinates := col.coordinates
  inverse := col.inverse
  ζ := col.ζ
  κ := col.κ
  η := col.η
  smooth_cutoffs := col.smooth_cutoffs
  ζ_spec := col.ζ_spec
  κ_spec := col.κ_spec
  η_spec := col.η_spec

theorem toLibrarySolves {d m : ℕ} {Ω : SmoothDomain d} {A : Coeff d m} {f g : TwoScale d m} {ε : ℝ}
    {u : Field d m} (h : Solves Ω A f g ε u) :
    BoundaryLayers.Solves (toLibraryDomain Ω) A f g ε u :=
  ⟨h.smooth, h.equation, h.trace⟩

theorem fromLibrarySolves {d m : ℕ} {Ω : SmoothDomain d} {A : Coeff d m} {f g : TwoScale d m} {ε : ℝ}
    {u : Field d m} (h : BoundaryLayers.Solves (toLibraryDomain Ω) A f g ε u) :
    Solves Ω A f g ε u :=
  ⟨h.smooth, h.equation, h.trace⟩

/-! ### Patches -/

/-- The same patches, in the library. -/
def toLibraryPatches {d : ℕ} (P : Patches d) : BoundaryLayers.Patches d where
  card := P.card
  birth := P.birth
  weight := P.weight
  ref := P.ref
  scale := P.scale

/-- The same patches, in the comparator. -/
def fromLibraryPatches {d : ℕ} (P : BoundaryLayers.Patches d) : Patches d where
  card := P.card
  birth := P.birth
  weight := P.weight
  ref := P.ref
  scale := P.scale

theorem toLibraryAdmissible {d : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {q : ℝ} {J : ℕ} {H : ℝ}
    {Hs : ℕ → ℝ} {σ : ℕ} {P : Patches d} (h : Admissible col q J H Hs σ P) :
    BoundaryLayers.Admissible (toLibraryCollar col) q J H Hs σ (toLibraryPatches P) :=
  ⟨h.birth_le, h.partition, h.overlap, h.ref_unit, h.scale_mem, h.ref_close, h.weight_smooth,
    h.weight_bound, h.gap, h.later_shorter⟩

theorem fromLibraryAdmissible {d : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {q : ℝ} {J : ℕ} {H : ℝ}
    {Hs : ℕ → ℝ} {σ : ℕ} {P : BoundaryLayers.Patches d}
    (h : BoundaryLayers.Admissible (toLibraryCollar col) q J H Hs σ P) :
    Admissible col q J H Hs σ (fromLibraryPatches P) :=
  ⟨h.birth_le, h.partition, h.overlap, h.ref_unit, h.scale_mem, h.ref_close, h.weight_smooth,
    h.weight_bound, h.gap, h.later_shorter⟩

theorem toLibraryAdmissibleTo {d : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {q : ℝ} {J k : ℕ} {H : ℝ}
    {Hs : ℕ → ℝ} {σ : ℕ} {P : Patches d} (h : AdmissibleTo col q J k H Hs σ P) :
    BoundaryLayers.AdmissibleTo (toLibraryCollar col) q J k H Hs σ (toLibraryPatches P) :=
  let ⟨Hs', hle, hP⟩ := h
  ⟨Hs', hle, toLibraryAdmissible hP⟩

/-! ### The fields of the expansion and the recursion -/

/-- The same fields, in the library. -/
def toLibraryFields {d m : ℕ} {P : Patches d} (E : Fields d m P) :
    BoundaryLayers.Fields d m (toLibraryPatches P) where
  W := E.W
  Z := E.Z
  Q := E.Q
  b := E.b
  K := E.K
  c := E.c
  Pc := E.Pc
  F := E.F
  v := E.v

/-- The same fields, in the comparator. -/
def fromLibraryFields {d m : ℕ} {P : Patches d} (E : BoundaryLayers.Fields d m (toLibraryPatches P)) :
    Fields d m P where
  W := E.W
  Z := E.Z
  Q := E.Q
  b := E.b
  K := E.K
  c := E.c
  Pc := E.Pc
  F := E.F
  v := E.v

theorem toLibraryLayerStep {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m} {ε : ℝ}
    {ν : Point d} {h : Point d × Point d → Value m} {Z' : LayerField d m} {Q' : Fin d → LayerField d m}
    {W Z : LayerField d m} {Q : Fin d → LayerField d m} {b : Point d × Point d → Value m}
    (s : LayerStep col A ε ν h Z' Q' W Z Q b) :
    BoundaryLayers.LayerStep (toLibraryCollar col) A ε ν h Z' Q' W Z Q b :=
  ⟨s.smooth, s.periodic, s.energy, s.flux, s.equation, s.trace, s.tail, s.remainder⟩

theorem fromLibraryLayerStep {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m} {ε : ℝ}
    {ν : Point d} {h : Point d × Point d → Value m} {Z' : LayerField d m} {Q' : Fin d → LayerField d m}
    {W Z : LayerField d m} {Q : Fin d → LayerField d m} {b : Point d × Point d → Value m}
    (s : BoundaryLayers.LayerStep (toLibraryCollar col) A ε ν h Z' Q' W Z Q b) :
    LayerStep col A ε ν h Z' Q' W Z Q b :=
  ⟨s.smooth, s.periodic, s.energy, s.flux, s.equation, s.trace, s.tail, s.remainder⟩

theorem toLibraryIsExpansion {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m}
    {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {J : ℕ} {P : Patches d} {E : Fields d m P}
    (h : IsExpansion col A χ f g ε J P E) :
    BoundaryLayers.IsExpansion (toLibraryCollar col) A χ f g ε J (toLibraryPatches P) (toLibraryFields E) :=
  ⟨fun α j hj hb => toLibraryLayerStep (h.layer α j hj hb), h.cell_start, h.cell_smooth, h.cell_flux,
    h.cell_equation, h.bulk_smooth, h.bulk_equation, h.bulk_trace, h.next_cell, h.next_flux⟩

theorem fromLibraryIsExpansion {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω} {A : Coeff d m}
    {χ : Corrector d m} {f g : TwoScale d m} {ε : ℝ} {J : ℕ} {P : Patches d}
    {E : BoundaryLayers.Fields d m (toLibraryPatches P)}
    (h : BoundaryLayers.IsExpansion (toLibraryCollar col) A χ f g ε J (toLibraryPatches P) E) :
    IsExpansion col A χ f g ε J P (fromLibraryFields E) :=
  ⟨fun α j hj hb => fromLibraryLayerStep (h.layer α j hj hb), h.cell_start, h.cell_smooth, h.cell_flux,
    h.cell_equation, h.bulk_smooth, h.bulk_equation, h.bulk_trace, h.next_cell, h.next_flux⟩

/-! ### The theorems -/

public theorem Expansion.AllOrders.proof : Expansion.AllOrders.Stmt := by
  intro d m Ω A c hd hA hc hAc f g hf hg
  obtain ⟨col, χ, hχ, h⟩ :=
    BoundaryLayers.Expansion.AllOrders.proof (toLibraryDomain Ω) A c hd hA hc hAc f g hf hg
  refine ⟨fromLibraryCollar col, χ, hχ, fun J => ?_⟩
  obtain ⟨H, Hs, P, E, u, ε₁, h1, hall, hest⟩ := h J
  refine ⟨H, Hs, fun ε => fromLibraryPatches (P ε), fun ε => fromLibraryFields (E ε), u, ε₁, h1,
    fun ε hε => ?_, hest⟩
  obtain ⟨hP, href, hE, hu⟩ := hall ε hε
  exact ⟨fromLibraryAdmissible hP, href, fromLibraryIsExpansion hE, fromLibrarySolves hu⟩

public theorem Expansion.CollarExists.proof : Expansion.CollarExists.Stmt :=
  fun Ω hd =>
    let ⟨col⟩ := BoundaryLayers.Expansion.CollarExists.proof (toLibraryDomain Ω) hd
    ⟨fromLibraryCollar col⟩

public theorem Expansion.CorrectorExists.proof : Expansion.CorrectorExists.Stmt :=
  fun ell A hA hs => BoundaryLayers.Expansion.CorrectorExists.proof ell A hA hs

public theorem Expansion.SolutionExists.proof : Expansion.SolutionExists.Stmt :=
  fun Ω ell A hd hA hs f g hf hg ε hε =>
    let ⟨u, hu, huniq⟩ :=
      BoundaryLayers.Expansion.SolutionExists.proof (toLibraryDomain Ω) ell A hd hA hs f g hf hg ε hε
    ⟨u, fromLibrarySolves hu, fun u' hu' => huniq u' (toLibrarySolves hu')⟩

public theorem Expansion.AdmissibleExists.proof : Expansion.AdmissibleExists.Stmt :=
  fun Ω col hd J =>
    let ⟨H, Hs, ε₀, h0, h⟩ :=
      BoundaryLayers.Expansion.AdmissibleExists.proof (toLibraryDomain Ω) (toLibraryCollar col) hd J
    ⟨H, Hs, ε₀, h0, fun ε hε =>
      let ⟨P, hP, hrest⟩ := h ε hε
      ⟨fromLibraryPatches P, fromLibraryAdmissible hP, hrest⟩⟩

public theorem Expansion.AdmissibleExtend.proof : Expansion.AdmissibleExtend.Stmt := by
  intro d Ω col hd
  obtain ⟨Cs, hC⟩ :=
    BoundaryLayers.Expansion.AdmissibleExtend.proof (toLibraryDomain Ω) (toLibraryCollar col) hd
  refine ⟨Cs, fun J B hJB H => ?_⟩
  obtain ⟨H', h⟩ := hC J B hJB H
  refine ⟨H', fun ε hε Hs σ P hP => ?_⟩
  obtain ⟨P', hP', hext⟩ := h ε hε Hs σ (toLibraryPatches P) (toLibraryAdmissible hP)
  exact ⟨fromLibraryPatches P', fromLibraryAdmissible hP', hext⟩

public theorem Expansion.Solvable.proof : Expansion.Solvable.Stmt := by
  intro d m Ω col ell A χ hd hA hs hχ J H Hs σ ε hε P hP f g hf hg
  obtain ⟨E, hE, hsmooth, huniq⟩ := BoundaryLayers.Expansion.Solvable.proof (toLibraryDomain Ω)
    (toLibraryCollar col) ell A χ hd hA hs hχ J H Hs σ ε hε (toLibraryPatches P)
    (toLibraryAdmissible hP) f g hf hg
  exact ⟨fromLibraryFields E, fromLibraryIsExpansion hE, hsmooth,
    fun E' hE' j hj => huniq (toLibraryFields E') (toLibraryIsExpansion hE') j hj⟩

public theorem Expansion.Bounds.proof : Expansion.Bounds.Stmt := by
  intro d m Ω col ell hd J a σ
  obtain ⟨k, h⟩ := BoundaryLayers.Expansion.Bounds.proof (m := m) (toLibraryDomain Ω) (toLibraryCollar col)
    ell hd J a σ
  refine ⟨k, fun M H Hs => ?_⟩
  obtain ⟨C, ε₀, hC, h0, h'⟩ := h M H Hs
  refine ⟨C, ε₀, hC, h0, ?_⟩
  intro A χ hA hs hM hχ f g N hf hg hfN hgN ε hε P hP E hE u hu
  exact h' A χ hA hs hM hχ f g N hf hg hfN hgN ε hε (toLibraryPatches P) (toLibraryAdmissibleTo hP)
    (toLibraryFields E) (toLibraryIsExpansion hE) u (toLibrarySolves hu)

public theorem Expansion.LrBounds.proof : Expansion.LrBounds.Stmt := by
  intro d m Ω col ell hd J a σ
  obtain ⟨k, h⟩ := BoundaryLayers.Expansion.LrBounds.proof (m := m) (toLibraryDomain Ω) (toLibraryCollar col)
    ell hd J a σ
  refine ⟨k, fun M H Hs => ?_⟩
  obtain ⟨C, ε₀, hC, h0, h'⟩ := h M H Hs
  refine ⟨C, ε₀, hC, h0, ?_⟩
  intro A χ hA hs hM hχ f g N hf hg hfN hgN ε hε P hP E hE u hu r hr
  exact h' A χ hA hs hM hχ f g N hf hg hfN hgN ε hε (toLibraryPatches P) (toLibraryAdmissibleTo hP)
    (toLibraryFields E) (toLibraryIsExpansion hE) u (toLibrarySolves hu) r hr

public theorem Expansion.GradientLower.proof : Expansion.GradientLower.Stmt :=
  fun Ω ell A hd hA hs f g hf hg hosc =>
    let ⟨c₀, hc, ε₀, h0, h⟩ :=
      BoundaryLayers.Expansion.GradientLower.proof (toLibraryDomain Ω) ell A hd hA hs f g hf hg hosc
    ⟨c₀, hc, ε₀, h0, fun ε hε u hu r hr => h ε hε u (toLibrarySolves hu) r hr⟩

public theorem Expansion.RelativeError.proof : Expansion.RelativeError.Stmt := by
  intro d m Ω col ell hd J σ
  obtain ⟨k, h⟩ := BoundaryLayers.Expansion.RelativeError.proof (m := m) (toLibraryDomain Ω)
    (toLibraryCollar col) ell hd J σ
  refine ⟨k, fun M H Hs => ?_⟩
  obtain ⟨C, ε₀, hC, h0, h'⟩ := h M H Hs
  refine ⟨C, ε₀, hC, h0, fun A χ hA hs hM hχ f g N hf hg hfN hgN ε hε P hP E hE u hu r hr => ?_⟩
  exact h' A χ hA hs hM hχ f g N hf hg hfN hgN ε hε (toLibraryPatches P) (toLibraryAdmissibleTo hP)
    (toLibraryFields E) (toLibraryIsExpansion hE) u (toLibrarySolves hu) r hr

public theorem Expansion.FlatNoLimit.proof : Expansion.FlatNoLimit.Stmt :=
  let ⟨Ω, g, x₀, hflat, hg, hx, h⟩ := BoundaryLayers.Expansion.FlatNoLimit.proof
  ⟨fromLibraryDomain Ω, g, x₀, hflat, hg, hx, fun u hu => h u fun ε hε => toLibrarySolves (hu ε hε)⟩

public theorem Expansion.FlatNoRate.proof : Expansion.FlatNoRate.Stmt :=
  let ⟨Ω, ν, g, x₀, hflat, hν, hg, hx, h⟩ := BoundaryLayers.Expansion.FlatNoRate.proof
  ⟨fromLibraryDomain Ω, ν, g, x₀, hflat, hν, hg, hx, fun u hu => h u fun ε hε => toLibrarySolves (hu ε hε)⟩

end BoundaryLayersComparator
