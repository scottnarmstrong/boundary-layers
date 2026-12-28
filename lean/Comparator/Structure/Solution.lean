/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Comparator.Structure.SolutionBasic
import BoundaryLayers.Proofs.Regularity.LayerTheorems
import BoundaryLayers.Proofs.Regularity.Theorems

/-!
The proofs, from the theorems of the library. The definitions of `SolutionBasic.lean` unfold to those of the library,
except that the structures are types of their own; `toLibrary...` and `fromLibrary...` carry them over, field by field.
The function `cellDerivs` is defined by recursion, so it agrees with that of the library by induction.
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

theorem toLibraryChart {D d : ℕ} {Ω : Domain d} {U : Set (Point D)} {ψ : Point D → Point d}
    (h : BoundaryChart Ω U ψ) : BoundaryLayers.BoundaryChart (toLibrary Ω) U ψ :=
  ⟨h.isOpen, h.smooth, h.mapsTo, h.injOn, h.immersion⟩

theorem fromLibrarySeries {D : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {C : ℕ → ℕ → ℝ}
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} {K₀ : Point (D + 1) × Point (D + 1) → W}
    {B : (Fin (D + 1) → ℤ) → (ℝ × Point D) × Point (D + 1) → W} {K : Point (D + 1) → Point (D + 1) → W}
    (h : BoundaryLayers.KernelSeries C e K₀ B K) : KernelSeries C e K₀ B K :=
  ⟨h.smooth, h.bound, h.periodic, h.profile, h.profile_bound, h.profile_periodic, h.support, h.hasSum⟩

theorem fromLibraryPrincipalSeries {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} {N : ℝ}
    {a : ι → Point D} {G : Point D → Point D [×(D + 1)]→L[ℝ] V} {w : ι → Point D [×(D + 1)]→L[ℝ] V}
    {Θ : ι → Point D → Point D [×(D + 1)]→L[ℝ] V} {F : Point D → V}
    (h : BoundaryLayers.PrincipalSeries N a G w Θ F) : PrincipalSeries N a G w Θ F :=
  ⟨h.locallyIntegrable, h.weak, h.masses, h.masses_le, h.continuous, h.bound, h.mean_zero, h.pairing⟩

theorem fromLibraryValueEnergy {d m : ℕ} {H : Tensor d m} {k : Fin d → ℤ} {φ ψ : Field d m} {ω : Point d} {N : ℝ}
    (h : BoundaryLayers.ValueEnergy H k φ ψ ω N) : ValueEnergy H k φ ψ ω N :=
  let ⟨w, hw, h⟩ := h
  ⟨w, ⟨hw.smooth, hw.bounded, hw.equation, hw.invariant, hw.periodic⟩, h⟩

theorem fromLibraryFluxEnergy {d m : ℕ} {H : Tensor d m} {k : Fin d → ℤ} {J J' : Point d → Vec (Fin d × Fin m)}
    {ω : Point d} {N : ℝ} (h : BoundaryLayers.FluxEnergy H k J J' ω N) : FluxEnergy H k J J' ω N :=
  let ⟨w, hw, h⟩ := h
  ⟨w, ⟨hw.smooth, hw.bounded, hw.equation, hw.invariant, hw.periodic⟩, h⟩

theorem cellDerivs_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : List (Fin d))
    (u : Point d → E) : BoundaryLayers.cellDerivs w u = cellDerivs w u := by
  induction w with
  | nil => rfl
  | cons i w h => exact congrArg (derivCoord i) h

theorem toLibraryCellJetBound {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ℝ} {u : Point d → E}
    (h : CellJetBound k B u) : BoundaryLayers.CellJetBound k B u := by
  intro w hw x
  rw [cellDerivs_eq]
  exact h w hw x

/-! ### Estimates for both kinds of data

`IsData` is `DirichletData` or `NeumannData`, and `IsData'` is the same in the library. -/

section Estimates

variable {ι : Type} [Fintype ι] {D m : ℕ}
  {IsData : Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m → BoundaryInput (D + 1) ι →
    (Point (D + 1) → Vec ι) → Prop}
  {IsData' : BoundaryLayers.Domain (D + 1) → Coeff (D + 1) m → Tensor (D + 1) m → Corrector (D + 1) m →
    BoundaryInput (D + 1) ι → (Point (D + 1) → Vec ι) → Prop}
  (hdata : ∀ Ω A H χstar g gbar, IsData Ω A H χstar g gbar → IsData' (toLibrary Ω) A H χstar g gbar)

include hdata

theorem structureEstimate (h : BoundaryLayers.StructureEstimate ι D m IsData') : StructureEstimate ι D m IsData := by
  obtain ⟨r, h⟩ := h
  refine ⟨r, fun ell => ?_⟩
  obtain ⟨C, h⟩ := h ell
  refine ⟨C, fun M A χ χstar H e hell hA hM hH he => ?_⟩
  obtain ⟨K₀, B, K, hK, hs, h⟩ := h M A χ χstar H e hell hA hM hH he
  exact ⟨K₀, B, K, hK, fromLibrarySeries hs, fun Ω g gbar hg hd => h (toLibrary Ω) g gbar hg (hdata _ _ _ _ _ _ hd)⟩

theorem localEstimate {j : ℕ}
    {P : Domain (D + 1) → Set (Point D) → (Point D → Point (D + 1)) → ℝ → (Point D → Vec ι) → Prop}
    {P' : BoundaryLayers.Domain (D + 1) → Set (Point D) → (Point D → Point (D + 1)) → ℝ → (Point D → Vec ι) → Prop}
    (hP : ∀ Ω U ψ N F, P' (toLibrary Ω) U ψ N F → P Ω U ψ N F)
    (h : BoundaryLayers.LocalEstimate ι D m IsData' j P') : LocalEstimate ι D m IsData j P := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, fun Ω U ψ φ ell M hψ hφ hc hs => ?_⟩
  obtain ⟨C, hC, h⟩ := h (toLibrary Ω) U ψ φ ell M (toLibraryChart hψ) hφ hc hs
  refine ⟨C, hC, fun A g χ χstar H gbar hell hA hM hg hH hd => ?_⟩
  obtain ⟨v, hv, h⟩ := h A g χ χstar H gbar hell hA hM hg hH (hdata _ _ _ _ _ _ hd)
  exact ⟨v, hv, hP _ _ _ _ _ h⟩

theorem regularityEstimate (h : BoundaryLayers.RegularityEstimate ι D m IsData') : RegularityEstimate ι D m IsData :=
  ⟨fun J p hp hJ => localEstimate hdata (fun _ _ _ _ _ h => h) (h.1 J p hp hJ),
    fun k θ p hp h0 h1 hk => localEstimate hdata (fun _ _ _ _ _ h => h) (h.2.1 k θ p hp h0 h1 hk),
    fun j h2 hj => localEstimate hdata (fun _ _ _ _ _ h => h) (h.2.2 j h2 hj)⟩

theorem differentiabilityEstimate (h : BoundaryLayers.DifferentiabilityEstimate ι D m IsData') :
    DifferentiabilityEstimate ι D m IsData :=
  fun Ω ell A g χ χstar H gbar hell hA hg hH hd =>
    h (toLibrary Ω) ell A g χ χstar H gbar hell hA hg hH (hdata _ _ _ _ _ _ hd)

theorem sharpnessEstimate (h : BoundaryLayers.SharpnessEstimate ι D m IsData') : SharpnessEstimate ι D m IsData :=
  fun Ω U ψ φ y₀ ell A g χ χstar H gbar v hψ hφ hc hs h0 hell hA hg hH hd =>
    h (toLibrary Ω) U ψ φ y₀ ell A g χ χstar H gbar v (toLibraryChart hψ) hφ hc hs h0 hell hA hg hH
      (hdata _ _ _ _ _ _ hd)

theorem noKinkEstimate (h : BoundaryLayers.NoKinkEstimate ι D m IsData') : NoKinkEstimate ι D m IsData :=
  ⟨localEstimate hdata (fun _ _ _ _ _ h => h) h.1,
    fun J p hp hJ => localEstimate hdata (fun _ _ _ _ _ h => h) (h.2.1 J p hp hJ),
    fun k θ p hp h0 h1 hk => localEstimate hdata (fun _ _ _ _ _ h => h) (h.2.2 k θ p hp h0 h1 hk)⟩

theorem rationalEstimate (h : BoundaryLayers.RationalEstimate ι D m IsData') : RationalEstimate ι D m IsData := by
  obtain ⟨o, h⟩ := h
  refine ⟨o, fun Ω U S S' ψ ell hψ hS hS' hU hi => ?_⟩
  obtain ⟨C, h⟩ := h (toLibrary Ω) U S S' ψ ell (toLibraryChart hψ) hS hS' hU hi
  exact ⟨C, fun A g χ χstar H gbar v hell hA hg hH hd =>
    h A g χ χstar H gbar v hell hA hg hH (hdata _ _ _ _ _ _ hd)⟩

theorem diophantineEstimate (h : BoundaryLayers.DiophantineEstimate ι D m IsData') :
    DiophantineEstimate ι D m IsData := by
  intro σ hσ
  obtain ⟨r, h⟩ := h σ hσ
  refine ⟨r, fun Ω ell => ?_⟩
  obtain ⟨C, C', h⟩ := h (toLibrary Ω) ell
  refine ⟨C, C', fun κ A g χ χstar H gbar v h0 h1 hell hA hg hH hd hv => ?_⟩
  obtain ⟨G, hG, h⟩ := h κ A g χ χstar H gbar v h0 h1 hell hA hg hH (hdata _ _ _ _ _ _ hd) hv
  refine ⟨G, fun U ψ hψ => hG U ψ (toLibraryChart hψ), fun l M hM => ⟨(h l M hM).1, fun U S ψ hψ => ?_⟩⟩
  exact (h l M hM).2 U S ψ (toLibraryChart hψ)

theorem kernelPhaseEstimate (h : BoundaryLayers.KernelPhaseEstimate ι D m IsData') :
    KernelPhaseEstimate ι D m IsData := by
  obtain ⟨o, h⟩ := h
  refine ⟨o, fun ell => ?_⟩
  obtain ⟨C, h⟩ := h ell
  refine ⟨C, fun M A χ χstar H hell hA hM hH => ?_⟩
  obtain ⟨K, hK, he, h⟩ := h M A χ χstar H hell hA hM hH
  exact ⟨K, hK, he, fun Ω g gbar hg hd => h (toLibrary Ω) g gbar hg (hdata _ _ _ _ _ _ hd)⟩

end Estimates

theorem dirichletData {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (g : BoundaryInput d (Fin m)) (gbar : Field d m) (h : DirichletData Ω A H χstar g gbar) :
    BoundaryLayers.DirichletData (toLibrary Ω) A H χstar g gbar := h

theorem neumannData {d m : ℕ} (Ω : Domain d) (A : Coeff d m) (H : Tensor d m) (χstar : Corrector d m)
    (g : BoundaryInput d (NeumannIndex d m)) (gbar : Point d → Vec (NeumannIndex d m))
    (h : NeumannData Ω A H χstar g gbar) : BoundaryLayers.NeumannData (toLibrary Ω) A H χstar g gbar := h

/-! ### Structure and regularity -/

public theorem Structure.Dirichlet.proof : Structure.Dirichlet.Stmt :=
  fun D m hD hm => structureEstimate dirichletData (BoundaryLayers.Structure.Dirichlet.proof D m hD hm)

public theorem Structure.Neumann.proof : Structure.Neumann.Stmt :=
  fun D m hD hm => structureEstimate neumannData (BoundaryLayers.Structure.Neumann.proof D m hD hm)

public theorem Regularity.Dirichlet.proof : Regularity.Dirichlet.Stmt :=
  fun D m hD hm => regularityEstimate dirichletData (BoundaryLayers.Regularity.Dirichlet.proof D m hD hm)

public theorem Regularity.Neumann.proof : Regularity.Neumann.Stmt :=
  fun D m hD hm => regularityEstimate neumannData (BoundaryLayers.Regularity.Neumann.proof D m hD hm)

public theorem Regularity.Jumps.proof : Regularity.Jumps.Stmt :=
  fun m hm => (BoundaryLayers.Regularity.Jumps.proof m hm).imp (localEstimate dirichletData fun _ _ _ _ _ h => h)
    (localEstimate neumannData fun _ _ _ _ _ h => h)

public theorem Regularity.Differentiable.proof : Regularity.Differentiable.Stmt :=
  fun D m hD hm => (BoundaryLayers.Regularity.Differentiable.proof D m hD hm).imp
    (differentiabilityEstimate dirichletData) (differentiabilityEstimate neumannData)

public theorem Regularity.Sharp.proof : Regularity.Sharp.Stmt :=
  fun D m hD hm => (BoundaryLayers.Regularity.Sharp.proof D m hD hm).imp (sharpnessEstimate dirichletData)
    (sharpnessEstimate neumannData)

public theorem Regularity.NoKink.proof : Regularity.NoKink.Stmt :=
  fun D m hD hm => (BoundaryLayers.Regularity.NoKink.proof D m hD hm).imp (noKinkEstimate dirichletData)
    (noKinkEstimate neumannData)

public theorem Regularity.Principal.proof : Regularity.Principal.Stmt :=
  fun D m hD hm => (BoundaryLayers.Regularity.Principal.proof D m hD hm).imp
    (localEstimate dirichletData fun _ _ _ _ _ ⟨I, hI, a, G, w, Θ, ha, h⟩ =>
      ⟨I, hI, a, G, w, Θ, ha, fromLibraryPrincipalSeries h⟩)
    (localEstimate neumannData fun _ _ _ _ _ ⟨I, hI, a, G, w, Θ, ha, h⟩ =>
      ⟨I, hI, a, G, w, Θ, ha, fromLibraryPrincipalSeries h⟩)

/-! ### The cone formula and the cones of the data -/

public theorem ConeFormula.Dirichlet.proof : ConeFormula.Dirichlet.Stmt := by
  intro D m ell A χ χstar H f f' hD hell hA hH hf hf'
  obtain ⟨h, hc, hd, hk⟩ := BoundaryLayers.ConeFormula.Dirichlet.proof D m ell A χ χstar H f f' hD hell hA hH hf hf'
  refine ⟨h, hc, hd, fun k hprim => ?_⟩
  obtain ⟨φ, φ', hφ, hφ', E, L, C, hL, hE⟩ := hk k hprim
  exact ⟨φ, φ', hφ, hφ', E, L, C, hL, fun ω h1 h0 => (hE ω h1 h0).imp_left fromLibraryValueEnergy⟩

public theorem ConeFormula.Neumann.proof : ConeFormula.Neumann.Stmt := by
  intro D m ell A χ χstar H g g' hD hell hA hH hg hg'
  obtain ⟨h, hc, hd, hk⟩ := BoundaryLayers.ConeFormula.Neumann.proof D m ell A χ χstar H g g' hD hell hA hH hg hg'
  refine ⟨h, hc, hd, fun k hprim => ?_⟩
  obtain ⟨J, J', hJ, hJ', E, L, C, hL, hE⟩ := hk k hprim
  exact ⟨J, J', hJ, hJ', E, L, C, hL, fun ω h1 h0 => (hE ω h1 h0).imp_left fromLibraryFluxEnergy⟩

public theorem ConeTrace.Neumann.proof : ConeTrace.Neumann.Stmt :=
  fun D m ell A χ χstar H g k hD hell hA hH hg hk =>
    BoundaryLayers.ConeTrace.Neumann.proof D m ell A χ χstar H g k hD hell hA hH hg hk

public theorem ConeData.Dirichlet.proof : ConeData.Dirichlet.Stmt := by
  intro D m Ω ell A g χ χstar H gbar v k x₀ hD hell hA hg hH hd hv hk hx hn
  obtain ⟨φ, φ', E₀, E, hφ, hφ', hE, h⟩ := BoundaryLayers.ConeData.Dirichlet.proof D m (toLibrary Ω) ell A g χ χstar H
    gbar v k x₀ hD hell hA hg hH hd hv hk hx hn
  exact ⟨φ, φ', E₀, E, hφ, hφ', fun ω h1 h0 =>
    ⟨fun β => fromLibraryValueEnergy ((hE ω h1 h0).1 β), (hE ω h1 h0).2⟩, h⟩

public theorem ConeData.Neumann.proof : ConeData.Neumann.Stmt := by
  intro D m Ω ell A g χ χstar H gbar v k x₀ hD hell hA hg hH hd hv hk hx hn
  obtain ⟨b, J, J', E₀, E, hb, hbn, hJ, hJ', hE, h⟩ := BoundaryLayers.ConeData.Neumann.proof D m (toLibrary Ω) ell A g
    χ χstar H gbar v k x₀ hD hell hA hg hH hd hv hk hx hn
  exact ⟨b, J, J', E₀, E, hb, hbn, hJ, hJ', fun ω h1 h0 =>
    ⟨fun l β => fromLibraryFluxEnergy ((hE ω h1 h0).1 l β), (hE ω h1 h0).2⟩, h⟩

public theorem SymbolScalar.proof : SymbolScalar.Stmt :=
  fun d ell H n ξ hell hs hn hξ h => BoundaryLayers.SymbolScalar.proof d ell H n ξ hell hs hn hξ h

/-! ### Expansions at single points -/

public theorem PointExpansion.Rational.proof : PointExpansion.Rational.Stmt :=
  fun D m hD hm => (BoundaryLayers.PointExpansion.Rational.proof D m hD hm).imp (rationalEstimate dirichletData)
    (rationalEstimate neumannData)

public theorem PointExpansion.Diophantine.proof : PointExpansion.Diophantine.Stmt :=
  fun D m hD hm => (BoundaryLayers.PointExpansion.Diophantine.proof D m hD hm).imp (diophantineEstimate dirichletData)
    (diophantineEstimate neumannData)

public theorem PointExpansion.Measure.proof : PointExpansion.Measure.Stmt :=
  fun D Ω σ hD hσ => BoundaryLayers.PointExpansion.Measure.proof D (toLibrary Ω) σ hD hσ

public theorem PointExpansion.Kernels.proof : PointExpansion.Kernels.Stmt :=
  fun D m hD hm => (BoundaryLayers.PointExpansion.Kernels.proof D m hD hm).imp (kernelPhaseEstimate dirichletData)
    (kernelPhaseEstimate neumannData)

public theorem PointExpansion.Layers.proof : PointExpansion.Layers.Stmt := by
  intro D m hD
  obtain ⟨o, h⟩ := BoundaryLayers.PointExpansion.Layers.proof D m hD
  refine ⟨o, fun ell => ?_⟩
  obtain ⟨C, h⟩ := h ell
  refine ⟨C, fun M A hell hA hM => ?_⟩
  obtain ⟨hf, hg⟩ := h M A hell hA hM
  exact ⟨fun f f' h1 h2 hb => hf f f' h1 h2 fun i => (hb i).imp toLibraryCellJetBound toLibraryCellJetBound,
    fun g g' h1 h2 hb => hg g g' h1 h2 fun a i j => (hb a i j).imp toLibraryCellJetBound toLibraryCellJetBound⟩

/-! ### The examples -/

public theorem KinksEverywhere.proof : KinksEverywhere.Stmt := by
  intro D a u S hD ha hS hc hu
  obtain ⟨⟨Ω, hΩ⟩, hgD, hgN, Z, hZ, h⟩ := BoundaryLayers.KinksEverywhere.proof D a u S hD ha hS hc hu
  refine ⟨⟨fromLibrary Ω, hΩ⟩, hgD, hgN, Z, hZ, fun η hη hη' => ?_⟩
  obtain ⟨hell, hA, χ, χstar, H, hH, h⟩ := h η hη hη'
  exact ⟨hell, hA, χ, χstar, H, hH, fun Ω hΩ => h (toLibrary Ω) hΩ⟩

public theorem Laminate.Dirichlet.proof : Laminate.Dirichlet.Stmt := by
  intro d hd η h0 h1
  obtain ⟨⟨Ω, hΩ⟩, hell, hA, hg, χ, χstar, H, hH, h⟩ := BoundaryLayers.Laminate.Dirichlet.proof d hd η h0 h1
  exact ⟨⟨fromLibrary Ω, hΩ⟩, hell, hA, hg, χ, χstar, H, hH, fun Ω hΩ => h (toLibrary Ω) hΩ⟩

public theorem Laminate.Neumann.proof : Laminate.Neumann.Stmt := by
  intro d hd η h0 h1
  obtain ⟨⟨Ω, hΩ⟩, hell, hA, hg, χ, χstar, H, hH, h⟩ := BoundaryLayers.Laminate.Neumann.proof d hd η h0 h1
  exact ⟨⟨fromLibrary Ω, hΩ⟩, hell, hA, hg, χ, χstar, H, hH, fun Ω hΩ => h (toLibrary Ω) hΩ⟩

end BoundaryLayersComparator
