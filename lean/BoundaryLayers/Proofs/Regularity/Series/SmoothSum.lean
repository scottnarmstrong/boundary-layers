/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Smooth summation on open sets for the series of cones. -/

open Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers.Series

variable {E V I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Uniform summable bounds yield a smooth sum on any open set. -/
public theorem smooth_sum_on {U : Set E} (hU : IsOpen U) {f : I → E → V} {M : ℕ → I → ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hM : ∀ j, Summable (M j))
    (hb : ∀ j i x, x ∈ U → ‖iteratedFDeriv ℝ j (f i) x‖ ≤ M j i) :
    ContDiffOn ℝ ∞ (fun x => ∑' i, f i x) U ∧
      ∀ j x, x ∈ U → iteratedFDeriv ℝ j (fun y => ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ j (f i) x := by
  classical
  let p (x : E) (j : ℕ) := ∑' i, iteratedFDeriv ℝ j (f i) x
  have hpsum (j : ℕ) (x : E) (hx : x ∈ U) : Summable (fun i => iteratedFDeriv ℝ j (f i) x) :=
    (hM j).of_norm_bounded (fun i => hb j i x hx)
  have hp : HasFTaylorSeriesUpToOn ∞ (fun x => ∑' i, f i x) p U := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [p, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      let L := (continuousMultilinearCurryFin0 ℝ E V).symm
      have he : L (∑' i, f i x) = ∑' i, L (f i x) := L.toContinuousLinearEquiv.map_tsum
      change (∑' i, L (f i x)).curry0 = _
      rw [← he]
      rfl
    · intro j hj x hx
      let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V
      have ht := hasFDerivAt_of_tendstoUniformlyOn hU
        (tendstoUniformlyOn_tsum (hM (j + 1)) (f := fun i y => fderiv ℝ (iteratedFDeriv ℝ j (f i)) y)
          (fun i y hy => by rw [norm_fderiv_iteratedFDeriv]; exact hb _ i y hy))
        (fun (s : Finset I) y hy => HasFDerivAt.fun_sum fun i _ => by
          have hc : ContDiffAt ℝ ∞ (f i) y := (hs i).contDiffAt (hU.mem_nhds hy)
          exact (hc.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top j)).hasFDerivAt)
        (fun y hy => (hpsum j y hy).hasSum) hx
      have he :
          (∑' i, fderiv ℝ (iteratedFDeriv ℝ j (f i)) x) = L (p x (j + 1)) := by
        simp only [fderiv_iteratedFDeriv, Function.comp_apply, p]
        exact L.toContinuousLinearEquiv.map_tsum.symm
      rw [he] at ht
      exact ht.hasFDerivWithinAt
    · intro j hj
      exact (tendstoUniformlyOn_tsum (hM j) (hb j)).continuousOn
        (Frequently.of_forall fun s => continuousOn_finsetSum _ fun i _ =>
          ContinuousOn.continuousOn_iteratedFDeriv (hs i) hU (by exact_mod_cast hj))
  refine ⟨hp.contDiffOn, fun j x hx => ?_⟩
  have he := hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j)
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) hU.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at he
  exact he.symm

end BoundaryLayers.Series
