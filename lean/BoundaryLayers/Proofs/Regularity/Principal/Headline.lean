/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Principal
public import BoundaryLayers.Statements.Regularity.Principal
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main

/-! Localization of the principal-value decomposition. -/

open MeasureTheory Set
open scoped ContDiff

namespace BoundaryLayers.Principal

private theorem principal_mono {D : ℕ} {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Point D → V} {a : ι → Point D} {G w Θ} {N N' : ℝ}
    (hD : 2 ≤ D) (hN₀ : 0 ≤ N) (hN : N ≤ N') (h : PrincipalSeries N a G w Θ F) :
    PrincipalSeries N' a G w Θ F := by
  refine ⟨h.locallyIntegrable, ?_, h.masses, h.masses_le.trans hN, h.continuous,
    ?_, h.mean_zero, h.pairing⟩
  · intro t ht
    refine (h.weak t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    exact Real.rpow_le_rpow (div_nonneg hN₀ ht.le) (div_le_div_of_nonneg_right hN ht.le)
      (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hD'))
  · obtain ⟨S, hS, hSle, hSb⟩ := h.bound
    exact ⟨S, hS, hSle.trans hN, hSb⟩

private theorem principal_of_structure {ι : Type} [Fintype ι] {D m : ℕ}
    {IsData : DataPredicate ι D m} (hD : 2 ≤ D) (h3 : RegLocalForm.Stmt)
    (hP : RegSpacePrincipal.Stmt) (hStruct : StructureEstimate ι D m IsData) :
    LocalEstimate ι D m IsData (D + 2) fun Ω U ψ N F =>
      ∃ (I : Type) (_ : Countable I) (a : I → Point D) (G : _) (w : _) (Θ : _),
        (∀ i, a i ∈ U ∧ RationalNormal Ω (ψ (a i))) ∧ PrincipalSeries N a G w Θ F := by
  apply local_of_series (by omega) h3 RegCharts.proof hStruct (D + 2)
  · rintro Ω U ψ F N N' hN₀ hN ⟨I, hI, a, G, w, Θ, ha, h⟩
    exact ⟨I, hI, a, G, w, Θ, ha, principal_mono hD hN₀ hN h⟩
  · intro Ω U ψ φ hψ hφ hφU L
    obtain ⟨Q, hQ, h⟩ := hP D L hD
    refine ⟨Q, hQ, fun I _ c a b F₀ B v ha hs => ?_⟩
    obtain ⟨G, w, Θ, h⟩ := h I (Vec ι) c a b F₀ B _ hs
    exact ⟨I, inferInstance, a, G, w, Θ, ha, h⟩

theorem headline_of_series (h1 : RegDirichletKernel.Stmt) (h2 : RegNeumannKernel.Stmt)
    (h3 : RegLocalForm.Stmt) (hP : RegSpacePrincipal.Stmt) : Regularity.Principal.Stmt :=
  fun D m hD hm => ⟨principal_of_structure hD h3 hP (Structure.Dirichlet.of_inputs h1 D m (by omega) hm),
    principal_of_structure hD h3 hP (Structure.Neumann.of_inputs h2 D m (by omega) hm)⟩

end BoundaryLayers.Principal
