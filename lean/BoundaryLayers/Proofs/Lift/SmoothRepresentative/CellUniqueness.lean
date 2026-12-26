/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lift.Energy
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniqueness of the Fourier coefficients of square-integrable cell slices,
used in the Sobolev recovery at SZ16 L1051–1059. -/

open Set Filter MeasureTheory
open scoped ContDiff BigOperators
noncomputable section

namespace BoundaryLayers
namespace LiftSmooth

variable {d : ℕ}

private def sectionCell (y : UnitAddTorus (Fin d)) : Point d :=
  vec fun i => (AddCircle.equivIco 1 0 (y i) : ℝ)

private theorem section_measurable : Measurable (sectionCell (d := d)) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro i
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply i))

private theorem section_right (y : UnitAddTorus (Fin d)) : cellQuotient (sectionCell y) = y := by
  funext i
  exact AddCircle.coe_equivIco

private theorem section_left {x : Point d} (hx : x ∈ cell d) : sectionCell (cellQuotient x) = x := by
  apply PiLp.ext
  intro i
  exact AddCircle.equivIco_coe_of_mem (by simpa using hx i)

private theorem section_left_ae :
    sectionCell (d := d) ∘ cellQuotient =ᵐ[torus d] id := by
  have he : cell d = ⋂ i : Fin d, (fun x : Point d => x i) ⁻¹' Ico (0 : ℝ) 1 := by
    ext x
    simp [cell]
  have hcell : MeasurableSet (cell d) := by
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hs : ∀ᵐ x ∂torus d, x ∈ cell d := ae_restrict_mem hcell
  exact hs.mono fun x hx => section_left hx

private theorem section_preserving :
    MeasurePreserving (sectionCell (d := d)) volume (torus d) := by
  have hq := (TorusQuotientMeasure.proof d).1
  refine ⟨section_measurable, ?_⟩
  rw [← hq.map_eq, Measure.map_map section_measurable hq.measurable,
    Measure.map_congr section_left_ae, Measure.map_id]

private def haarCell (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

private theorem haarCell_volume : haarCell d = volume := by
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  exact (by simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1)).symm)

private theorem coeff_quotient {u : Point d → ℂ} (hu : MemLp u 2 (torus d))
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (u ∘ sectionCell) k = cellCoeff u k := by
  let f (y : UnitAddTorus (Fin d)) := UnitAddTorus.mFourier (-k) y * u (sectionCell y)
  have hq := (TorusQuotientMeasure.proof d).1
  have hu' := hu.comp_measurePreserving section_preserving
  have hf : AEStronglyMeasurable f volume :=
    (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.mul hu'.aestronglyMeasurable
  have hmap : ∫ y, f y = ∫ x, f (cellQuotient x) ∂torus d := by
    rw [← hq.map_eq]
    exact integral_map hq.measurable.aemeasurable (hq.map_eq.symm ▸ hf)
  unfold UnitAddTorus.mFourierCoeff cellCoeff average
  simp only [smul_eq_mul, Function.comp_apply]
  change (∫ y, f y ∂haarCell d) = _
  rw [haarCell_volume, hmap]
  apply integral_congr_ae
  filter_upwards [section_left_ae (d := d)] with x hx
  change sectionCell (cellQuotient x) = x at hx
  simp only [f, cellCharacter, hx]

/-- Equality of all cell Fourier coefficients determines an L² function. -/
public theorem cell_coeff_unique {u v : Point d → ℂ} (hu : MemLp u 2 (torus d))
    (hv : MemLp v 2 (torus d)) (h : ∀ k, cellCoeff u k = cellCoeff v k) :
    u =ᵐ[torus d] v := by
  have hu' : MemLp (u ∘ sectionCell) 2 (haarCell d) := by
    rw [haarCell_volume]; exact hu.comp_measurePreserving section_preserving
  have hv' : MemLp (v ∘ sectionCell) 2 (haarCell d) := by
    rw [haarCell_volume]; exact hv.comp_measurePreserving section_preserving
  let U := hu'.toLp (u ∘ sectionCell)
  let V := hv'.toLp (v ∘ sectionCell)
  have hc (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff U k = UnitAddTorus.mFourierCoeff V k := by
    have hcoef {q r : UnitAddTorus (Fin d) → ℂ} (he : q =ᵐ[haarCell d] r) :
        UnitAddTorus.mFourierCoeff q k = UnitAddTorus.mFourierCoeff r k :=
      integral_congr_ae (he.mono fun _ h => congrArg (fun z => UnitAddTorus.mFourier (-k) _ • z) h)
    calc
      _ = UnitAddTorus.mFourierCoeff (u ∘ sectionCell) k := hcoef hu'.coeFn_toLp
      _ = cellCoeff u k := coeff_quotient hu k
      _ = cellCoeff v k := h k
      _ = UnitAddTorus.mFourierCoeff (v ∘ sectionCell) k := (coeff_quotient hv k).symm
      _ = _ := (hcoef hv'.coeFn_toLp).symm
  have hUV : U = V := by
    apply (UnitAddTorus.mFourierBasis (d := Fin d)).repr.injective
    apply lp.ext
    funext k
    exact (UnitAddTorus.mFourierBasis_repr U k).trans ((hc k).trans (UnitAddTorus.mFourierBasis_repr V k).symm)
  have hU : ⇑U =ᵐ[haarCell d] u ∘ sectionCell := hu'.coeFn_toLp
  have hV : ⇑V =ᵐ[haarCell d] v ∘ sectionCell := hv'.coeFn_toLp
  rw [hUV] at hU
  have he : u ∘ sectionCell =ᵐ[volume] v ∘ sectionCell := haarCell_volume ▸ hU.symm.trans hV
  have hh := (TorusQuotientMeasure.proof d).1.quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [hh, section_left_ae (d := d)] with x hx hs
  change u (sectionCell (cellQuotient x)) = v (sectionCell (cellQuotient x)) at hx
  change sectionCell (cellQuotient x) = x at hs
  simpa only [hs] using hx

end LiftSmooth
end BoundaryLayers
