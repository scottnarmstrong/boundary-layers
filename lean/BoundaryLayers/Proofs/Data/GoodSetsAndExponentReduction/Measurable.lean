/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
public import BoundaryLayers.Statements.Dio.Normals
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Measurability from the pair bound in SZ17 L688–693 and the good locus
in SZ16 L2722–2737. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace BoundaryLayers

private theorem continuousOn_certificate {d : ℕ} {ι : Type} [Fintype ι]
    {Ω : Domain d} {γ B a : ℝ} {u : Point d → Vec ι}
    (hγ : 0 < γ) (hB : 0 ≤ B) (ha : 0 < a) (hu : DataTwoPointBound Ω γ u B) :
    ContinuousOn u (boundary Ω ∩ {x | a ≤ boundaryKappa Ω x}) := by
  let L : ℝ≥0 := ⟨B * (a ^ (-γ) + a ^ (-γ)), by positivity⟩
  apply LipschitzOnWith.continuousOn (K := L)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hpow {z : Point d} (hz : a ≤ boundaryKappa Ω z) :
      boundaryKappa Ω z ^ (-γ) ≤ a ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos ha hz (neg_nonpos.mpr hγ.le)
  rw [dist_eq_norm]
  calc
    ‖u x - u y‖ ≤ B * dist x y * (boundaryKappa Ω x ^ (-γ) + boundaryKappa Ω y ^ (-γ)) :=
      hu.2 x hx.1 (ha.trans_le hx.2) y hy.1 (ha.trans_le hy.2)
    _ ≤ B * dist x y * (a ^ (-γ) + a ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hpow hx.2) (hpow hy.2))
        (mul_nonneg hB dist_nonneg)
    _ = (L : ℝ) * dist x y := by
      change _ = B * (a ^ (-γ) + a ^ (-γ)) * dist x y
      ring

/-- The countable positive-certificate sets give a.e. strong measurability.
The size bound holds on their full-measure union. -/
public theorem DataMeasurableFromPairs.of_inputs
    (tail : ∀ {d : ℕ}, DioBoundaryTail.Stmt (d := d)) : DataMeasurableFromPairs.Stmt := by
  intro d Ω hd ι _ u γ B hγ hB hu
  obtain ⟨hκ, hpos, _⟩ := tail hd Ω
  have hbd : ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  let cutoff (j : ℕ) : ℝ := 1 / (j + 1)
  let S (j : ℕ) : Set (Point d) := boundary Ω ∩ {x | cutoff j ≤ boundaryKappa Ω x}
  have hcover : ∀ᵐ x ∂surface Ω, x ∈ ⋃ j, S j := by
    filter_upwards [hbd, hpos] with x hx hk
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hk.1
    exact mem_iUnion.mpr ⟨j, hx, hj.le⟩
  have hmeas : AEStronglyMeasurable u (surface Ω) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hcover]
    apply aestronglyMeasurable_iUnion_iff.mpr
    intro j
    have hj : 0 < cutoff j := by dsimp [cutoff]; positivity
    exact (continuousOn_certificate hγ hB hj hu).aestronglyMeasurable
      (isClosed_frontier.measurableSet.inter (measurableSet_le measurable_const hκ))
  have hsize : ∀ᵐ x ∂surface Ω, ‖u x‖ ≤ B := by
    filter_upwards [hbd, hpos] with x hx hk
    exact hu.1 x hx hk.1
  exact ⟨memLp_top_of_bound hmeas B hsize, hsize⟩

end BoundaryLayers
