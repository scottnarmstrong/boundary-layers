/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Series
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! One-sided derivative limits and telescoping sums for the series of cones. -/

open Set Filter
open scoped Topology

namespace BoundaryLayers.Series

variable {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]

/-- A Lipschitz function on a right interval has a limit at the left endpoint. -/
public theorem tendsto_right_of_lipschitz {g : ℝ → V} {R M : ℝ} (hR : 0 < R)
    (hM : 0 ≤ M) (h : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, dist (g a) (g b) ≤ M * dist a b) :
    ∃ l, Tendsto g (𝓝[>] 0) (𝓝 l) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  let d := min R (ε / (M + 1))
  have hd : 0 < d := lt_min hR (div_pos hε (by linarith))
  have hmem : Ioo 0 d ∈ 𝓝[>] (0 : ℝ) := (nhdsGT_basis 0).mem_of_mem hd
  refine ⟨g '' Ioo 0 d, Filter.mem_map.mpr (Filter.mem_of_superset hmem (subset_preimage_image _ _)), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hds : d ≤ R := min_le_left _ _
  have hab : dist a b < d := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  refine (h a ⟨ha.1, ha.2.trans_le hds⟩ b ⟨hb.1, hb.2.trans_le hds⟩).trans_lt ?_
  have hdist : dist a b < ε / (M + 1) := hab.trans_le (min_le_right _ _)
  have hmul : dist a b * (M + 1) < ε := (lt_div_iff₀ (by linarith)).1 hdist
  nlinarith [dist_nonneg (x := a) (y := b)]

/-- A summably dominated family of successive differences permits the two limits to be exchanged. -/
public theorem tendsto_telescope {X : Type*} {l : Filter X} [NeBot l]
    {f : ℕ → X → V} {F : X → V} {v : ℕ → V} {M : ℕ → ℝ}
    (hM : Summable M) (hv : ∀ i, Tendsto (f i) l (𝓝 (v i)))
    (hs : ∀ᶠ x in l, Tendsto (fun i => f i x) atTop (𝓝 (F x)))
    (hb : ∀ᶠ x in l, ∀ i, ‖f (i + 1) x - f i x‖ ≤ M i) :
    ∃ L, Tendsto v atTop (𝓝 L) ∧ Tendsto F l (𝓝 L) := by
  let g (x : X) (i : ℕ) := f (i + 1) x - f i x
  let w (i : ℕ) := v (i + 1) - v i
  have hg (i : ℕ) : Tendsto (g · i) l (𝓝 (w i)) := (hv (i + 1)).sub (hv i)
  have hw (i : ℕ) : ‖w i‖ ≤ M i :=
    le_of_tendsto (hg i).norm (hb.mono fun _ hx => hx i)
  have hsw : Summable w := hM.of_norm_bounded hw
  have hwlim := hsw.hasSum.tendsto_sum_nat.const_add (v 0)
  have hvl : Tendsto v atTop (𝓝 (v 0 + ∑' i, w i)) := by
    convert hwlim using 1
    ext n
    dsimp only [w]
    rw [Finset.sum_range_sub]
    abel
  have hgl := (hv 0).add (tendsto_tsum_of_dominated_convergence hM hg hb)
  have heq : (fun x => f 0 x + ∑' i, g x i) =ᶠ[l] F := by
    filter_upwards [hs, hb] with x hx hx'
    have hsg : Summable (g x) := hM.of_norm_bounded hx'
    apply tendsto_nhds_unique (hsg.hasSum.tendsto_sum_nat.const_add (f 0 x))
    convert hx using 1
    ext n
    dsimp only [g]
    rw [Finset.sum_range_sub (fun i => f i x)]
    abel
  exact ⟨_, hvl, hgl.congr' heq⟩

end BoundaryLayers.Series
