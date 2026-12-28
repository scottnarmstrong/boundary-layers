/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.ConeTerms
import BoundaryLayers.Proofs.Regularity.RationalLayer.Average

/-! Linearity of the change in the prescribed Neumann datum. -/

open MeasureTheory ContinuousLinearMap

namespace BoundaryLayers.ConeGreen

variable {d m : ℕ}

private noncomputable def tangentMap (i j : Fin d) : Point d →L[ℝ] Point d :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (basis j) -
    (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basis i)

private noncomputable def datumMap (g : Fin d → Fin d → Field d m) (θ : Point d) :
    Point d →L[ℝ] Value m :=
  ∑ i, ∑ j, (fderiv ℝ (g i j) θ).comp (tangentMap i j)

private theorem datumMap_apply (g : Fin d → Fin d → Field d m) (θ n : Point d) :
    datumMap g θ n = liftTangentDatum n g θ := by
  simp only [datumMap, sum_apply, comp_apply, tangentMap, sub_apply, smulRight_apply]
  rfl

/-- The trace pairing with the derivative of the prescribed flux is an ambient continuous linear form. -/
public theorem exists_neumann_datum_form {g : Fin d → Fin d → Field d m}
    (hg : ∀ i j, TorusSmooth (g i j)) {v : Field d m} (hv : TorusSmooth v) :
    ∃ L : Point d →L[ℝ] ℝ, ∀ n, L n = average fun θ => inner ℝ (v θ) (liftTangentDatum n g θ) := by
  have smooth (n : Point d) : TorusSmooth (liftTangentDatum n g) := by
    refine ⟨ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (RationalLayer.dirDeriv_smooth (hg i j) (tangent n i j)).1, fun θ z => ?_⟩
    unfold liftTangentDatum
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (RationalLayer.dirDeriv_smooth (hg i j) (tangent n i j)).2 θ z
  have hint (n : Point d) : Integrable (fun θ => inner ℝ (v θ) (datumMap g θ n)) (torus d) := by
    simp only [datumMap_apply]
    have hs := smooth n
    exact RationalLayer.torus_integrable (hv.1.continuous.inner (𝕜 := ℝ) hs.1.continuous)
      (fun θ z => congrArg₂ (inner ℝ) (hv.2 θ z) (hs.2 θ z))
  let L : Point d →ₗ[ℝ] ℝ :=
    { toFun := fun n => average fun θ => inner ℝ (v θ) (datumMap g θ n)
      map_add' := fun n p => by
        simp only [average, map_add, inner_add_right, integral_add (hint n) (hint p)]
      map_smul' := fun r n => by
        simp only [average, map_smul, real_inner_smul_right, integral_const_mul, smul_eq_mul,
          RingHom.id_apply] }
  exact ⟨L.toContinuousLinearMap, fun n => by
    change (average fun θ => inner ℝ (v θ) (datumMap g θ n)) = _
    simp only [datumMap_apply]⟩

end BoundaryLayers.ConeGreen
