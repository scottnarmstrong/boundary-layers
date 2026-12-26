/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Torus
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The periodic cell and torus in SZ17 L164–174 and L499–504. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

private theorem productCellMeasure (d : ℕ) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => (x i : UnitAddCircle))
      (volume.restrict (univ.pi fun _ : Fin d => Ico (0 : ℝ) 1)) volume := by
  have hfaces : (univ.pi fun _ : Fin d => Ico (0 : ℝ) 1) =ᵐ[volume]
      (univ.pi fun _ : Fin d => Ioc (0 : ℝ) 1) :=
    Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  change MeasurePreserving _ _ (Measure.pi fun _ : Fin d => (volume : Measure UnitAddCircle))
  rw [Measure.restrict_congr_set hfaces, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ => by
    simpa using UnitAddCircle.measurePreserving_mk 0

/-- Transport the cell volume to the product of unit circles, as used in SZ17 L503. -/
public theorem TorusQuotientMeasure.proof : TorusQuotientMeasure.Stmt := by
  intro d
  let box : Set (Fin d → ℝ) := univ.pi fun _ => Ico (0 : ℝ) 1
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcell : WithLp.ofLp ⁻¹' box = cell d := by
    ext x
    simp [box, cell]
  have hcoords : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ))
      (torus d) (volume.restrict box) := by
    unfold torus
    rw [← hcell]
    exact (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage hbox
  refine ⟨(productCellMeasure d).comp hcoords, ?_⟩
  have hmass := hcoords.measure_preimage (s := univ) MeasurableSet.univ
  rw [preimage_univ] at hmass
  rw [hmass]
  simp [box, Measure.restrict_apply, Real.volume_pi_Ico]

/-- Integer translations reduce every point to the half-open cell (SZ17 L164–167). -/
public theorem TorusCellRepresentative.proof : TorusCellRepresentative.Stmt := by
  intro d x
  let z : Fin d → ℤ := fun i => ⌊x i⌋
  refine ⟨vec (fun i => x i - z i), ?_, z, ?_⟩
  · intro i
    exact ⟨sub_nonneg.mpr (Int.floor_le (x i)),
      sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Int.lt_floor_add_one (x i))⟩
  · apply PiLp.ext
    intro i
    change x i = x i - (z i : ℝ) + (z i : ℝ)
    exact (sub_add_cancel _ _).symm

private theorem cellQuotient_open (d : ℕ) :
    IsOpenQuotientMap (cellQuotient (d := d)) := by
  have hprod : IsOpenQuotientMap
      (Pi.map fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact hprod.comp (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenQuotientMap

private theorem cellQuotient_fiber {d : ℕ} {x y : Point d}
    (h : cellQuotient x = cellQuotient y) : ∃ z : Fin d → ℤ, x = y + lattice z := by
  have hcoord (i : Fin d) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have heq : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, heq, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
    exact ⟨n, by simpa using hn⟩
  choose z hz using hcoord
  refine ⟨z, PiLp.ext fun i => ?_⟩
  change x i = y i + (z i : ℝ)
  rw [hz, add_sub_cancel]

/-- Continuous periodic data define continuous functions on the torus (SZ17 L164–174). -/
public theorem TorusContinuousDescend.proof : TorusContinuousDescend.Stmt := by
  intro d u hu hperiod
  have hfactors : u.FactorsThrough (cellQuotient (d := d)) := by
    intro x y hxy
    obtain ⟨z, hz⟩ := cellQuotient_fiber hxy
    rw [hz, hperiod y z]
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff u).mp hfactors
  have hcont : Continuous f := (cellQuotient_open d).continuous_comp_iff.mp (hf ▸ hu)
  exact ⟨⟨f, hcont⟩, fun x => (congrFun hf x).symm⟩

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_derivCoord {u : Point d → E} (hu : TorusSmooth u) (i : Fin d) :
    TorusSmooth (derivCoord i u) := by
  constructor
  · exact (hu.1.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  · intro x z
    have htranslate : (fun y => u (y + lattice z)) = u :=
      funext fun y => hu.2 y z
    unfold derivCoord
    rw [← fderiv_comp_add_right, htranslate]

private theorem smooth_cellDerivs {u : Point d → E} (hu : TorusSmooth u)
    (w : List (Fin d)) : TorusSmooth (cellDerivs w u) := by
  induction w with
  | nil => simpa only [cellDerivs] using hu
  | cons i w ih => simpa only [cellDerivs] using smooth_derivCoord ih i

private def closedCell (d : ℕ) : Set (Point d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

private theorem isCompact_closedCell (d : ℕ) : IsCompact (closedCell d) := by
  let coords := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hbox : IsCompact (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have heq : closedCell d = coords ⁻¹' (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext x
    simp only [closedCell, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rfl
  rw [heq]
  exact coords.isCompact_preimage.mpr hbox

private theorem cell_subset_closedCell (d : ℕ) : cell d ⊆ closedCell d :=
  fun _ hx i => Ico_subset_Icc_self (hx i)

omit [NormedSpace ℝ E] in
private theorem periodic_norm_bound {u : Point d → E} (hu : Continuous u)
    (hp : Periodic u) : ∃ B : ℝ, ∀ x, ‖u x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedCell d).bddAbove_image hu.norm.continuousOn
  refine ⟨B, fun x => ?_⟩
  obtain ⟨y, hy, z, rfl⟩ := TorusCellRepresentative.proof d x
  rw [hp y z]
  exact hB (mem_image_of_mem _ (cell_subset_closedCell d hy))

/-- Smooth periodic data and their coordinate derivatives are integrable and
bounded to each finite order (SZ17 L149 and L164–174). -/
public theorem TorusSmoothData.proof : TorusSmoothData.Stmt := by
  intro d E _ _ _ u hu
  have hs (w : List (Fin d)) := smooth_cellDerivs hu w
  constructor
  · intro w
    refine ⟨hs w, ?_⟩
    exact ((hs w).1.continuous.continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedCell d)).mono_set (cell_subset_closedCell d)
  · intro k
    classical
    have hbound (w : List (Fin d)) : ∃ B : ℝ, ∀ x, ‖cellDerivs w u x‖ ≤ B :=
      periodic_norm_bound (hs w).1.continuous (hs w).2
    choose bound hbound using hbound
    obtain ⟨B, hB⟩ := ((List.finite_length_le (Fin d) k).image bound).bddAbove
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro w hw x
    exact (hbound w x).trans ((hB (mem_image_of_mem bound hw)).trans (le_max_right _ _))

end BoundaryLayers
