/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Data
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts

/-! Smooth periodic data have bounds of every order. -/

open Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.ExpMain

variable {d m : ℕ}

private theorem cell_subset_closedBall : cell d ⊆ closedBall (0 : Point d) d := by
  intro y hy
  rw [mem_closedBall_zero_iff]
  have h : ‖y‖ ≤ ∑ i, ‖y i‖ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one, mul_one]
    simp
  refine h.trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp))
  rw [Real.norm_of_nonneg (hy i).1]
  exact (hy i).2.le

/-- A smooth function which is periodic in the second variable has bounded derivatives over compact sets of the
first variable. -/
private theorem exists_periodic_bound {O K : Set (Point d)} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {F : TwoScale d m} (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ))
    (hper : ∀ x, Periodic fun y => F (x, y)) (k : ℕ) :
    ∃ N : ℝ, ∀ i ≤ k, ∀ x ∈ K, ∀ y, ‖iteratedFDeriv ℝ i F (x, y)‖ ≤ N := by
  have hopen : IsOpen (O ×ˢ (univ : Set (Point d))) := hO.prod isOpen_univ
  have hbound : ∀ i : ℕ, ∃ C : ℝ, ∀ z ∈ K ×ˢ closedBall (0 : Point d) d,
      ‖iteratedFDeriv ℝ i F z‖ ≤ C := by
    intro i
    have hcont : ContinuousOn (iteratedFDeriv ℝ i F) (O ×ˢ univ) :=
      (hF.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) hopen.uniqueDiffOn).congr
        (fun x hx => (iteratedFDerivWithin_of_isOpen i hopen hx).symm)
    exact (hK.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (hcont.mono (prod_mono hKO (subset_univ _)))
  choose C hC using hbound
  refine ⟨∑ i ∈ Finset.range (k + 1), |C i|, fun i hi x hx y => ?_⟩
  obtain ⟨y₀, hy₀, z, rfl⟩ := TorusCellRepresentative.proof d y
  have hshift : (fun w : Point d × Point d => F (w + (0, lattice z))) = F := by
    funext w
    rw [show w + (0, lattice z) = (w.1, w.2 + lattice z) by
      ext <;> simp]
    exact hper w.1 w.2 z
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) i ((0 : Point d), lattice z) (x, y₀)
  rw [hshift, show (x, y₀) + ((0 : Point d), lattice z) = (x, y₀ + lattice z) by
    ext <;> simp] at he
  rw [← he]
  refine (hC i (x, y₀) ⟨hx, cell_subset_closedBall hy₀⟩).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

public theorem exists_dataBound (Ω : SmoothDomain d) {f : TwoScale d m} (hf : SmoothDatum f) (k : ℕ) :
    ∃ N : ℝ, DataBound Ω k N f :=
  exists_periodic_bound (O := univ) isOpen_univ Ω.bounded.isCompact_closure (subset_univ _)
    hf.1.contDiffOn hf.2 k

public theorem exists_boundaryDataBound {Ω : SmoothDomain d} (col : Collar Ω) {g : TwoScale d m}
    (hg : SmoothDatum g) (k : ℕ) : ∃ N : ℝ, BoundaryDataBound col k N g := by
  have hr := col.radius_pos
  have hsm : ContDiffOn ℝ ∞ (fun z : Point d × Point d => g (col.foot z.1, z.2))
      (thickening (2 * col.radius) Ω.boundary ×ˢ univ) :=
    hg.1.comp_contDiffOn ((col.smooth.1.comp contDiffOn_fst fun z hz => hz.1).prodMk contDiffOn_snd)
  obtain ⟨N, hN⟩ := exists_periodic_bound (K := cthickening col.radius Ω.boundary) isOpen_thickening
    ((Collar.isCompact_boundary Ω).cthickening)
    (cthickening_subset_thickening' (by linarith) (by linarith) _) hsm
    (fun x => hg.2 (col.foot x)) k
  exact ⟨N, fun i hi x hx y => hN i hi x (thickening_subset_cthickening _ _ hx) y⟩

end BoundaryLayers.ExpMain
