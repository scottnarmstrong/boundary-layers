/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Convergence
import BoundaryLayers.Proofs.Found.SmoothAndCompactEnergyDensity.Main
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Localized duality in PROOF §6.4 for the complement in SZ16 L3140–3143. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem restrict_rateTestRegion (Ω : Domain d) (S : Finset (Point d))
    (a : Point d → ℝ) (p : Point d → Point d) (ha : ∀ x ∈ S, 0 < a x) :
    volume.restrict (Ω.interior \ dioCollar Ω S a p) =
      volume.restrict (rateTestRegion Ω S a p) := by
  classical
  let Z := ⋃ i ∈ (S : Set (Point d)), Metric.sphere (p i) (3 * a i)
  have hZ : volume Z = 0 := by
    apply measure_biUnion_null_iff S.countable_toSet |>.2
    intro i hi
    exact Measure.addHaar_sphere_of_ne_zero volume _ (ne_of_gt (mul_pos (by norm_num) (ha i hi)))
  apply Measure.restrict_congr_set
  have haz : ∀ᵐ x ∂volume, x ∉ Z := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hZ)
  filter_upwards [haz] with x hx
  have hball (i : Point d) (hi : i ∈ S) :
      x ∈ Metric.closedBall (p i) (3 * a i) ↔ x ∈ Metric.ball (p i) (3 * a i) := by
    have hne : dist x (p i) ≠ 3 * a i := by
      intro he
      exact hx (mem_iUnion₂.mpr ⟨i, hi, Metric.mem_sphere.mpr he⟩)
    simp only [Metric.mem_closedBall, Metric.mem_ball]
    exact ⟨fun h => lt_of_le_of_ne h hne, fun h => h.le⟩
  have he : (x ∈ ⋃ i ∈ (S : Set (Point d)), Metric.closedBall (p i) (3 * a i)) ↔
      (x ∈ ⋃ i ∈ (S : Set (Point d)), Metric.ball (p i) (3 * a i)) := by
    simp only [mem_iUnion, Finset.mem_coe]
    exact exists_congr fun i => exists_congr fun hi => hball i hi
  simp only [dioCollar, rateTestRegion, Set.mem_sdiff, mem_inter_iff, he]
  apply propext
  exact ⟨fun ⟨h, hn⟩ => ⟨h, fun hm => hn ⟨h, hm⟩⟩,
    fun ⟨h, hn⟩ => ⟨h, fun hm => hn hm.2⟩⟩

private theorem compactDuality {U : Set (Point d)} (hU : IsOpen U)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) {u : Field d m}
    (hu : MemLp u 2 (volume.restrict U)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ F : Field d m, EnergyTest .dirichlet U F →
      |∫ x in U, inner ℝ (u x) (F x)| ≤ B * normLp 2 (volume.restrict U) F) :
    normLp 2 (volume.restrict U) u ≤ B := by
  let μ := volume.restrict U
  obtain ⟨F, hF, hlim⟩ := CompactTestDensity.proof U hU hne hb false u hu (by simp)
  let v := hu.toLp u
  let w := fun j => (hF j).2.1.toLp (F j)
  have norm_eq {f : Field d m} (hf : MemLp f 2 μ) :
      ‖hf.toLp f‖ = normLp 2 μ f := by
    simp [Lp.norm_toLp, normLp, exponent, toReal_eLpNorm]
  have hdist (j : ℕ) : dist (w j) v = normLp 2 μ (F j - u) := by
    rw [dist_eq_norm, ← norm_eq ((hF j).2.1.sub hu), MemLp.toLp_sub]
  have ht : Tendsto w atTop (𝓝 v) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [hdist] using hlim)
  have hbound (j : ℕ) : |inner ℝ v (w j)| ≤ B * ‖w j‖ := by
    rw [L2.inner_def, norm_eq (hF j).2.1]
    have heq : (fun x => inner ℝ (v x) (w j x)) =ᵐ[μ]
        (fun x => inner ℝ (u x) (F j x)) := by
      filter_upwards [hu.coeFn_toLp, (hF j).2.1.coeFn_toLp] with x hx hy
      rw [show v x = u x from hx, show w j x = F j x from hy]
    rw [integral_congr_ae heq]
    exact h (F j) (hF j).1
  have hsq : |inner ℝ v v| ≤ B * ‖v‖ :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.inner ht).abs
      (ht.norm.const_mul B) (Eventually.of_forall hbound)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hsq
  rw [← norm_eq hu]
  change ‖v‖ ≤ B
  by_contra! hn
  nlinarith [mul_pos (hB.trans_lt hn) (sub_pos.mpr hn)]

/-- Compact tests on the open complement control the norm on the complement
of the open balls. See SZ16 L3140–3143 and PROOF §6.4. -/
public theorem RateOffCollarDual.proof : RateOffCollarDual.Stmt := by
  intro d m Ω S a p u B _ ha hB hu htest
  rw [restrict_rateTestRegion Ω S a p ha]
  let U := rateTestRegion Ω S a p
  have hsub : U ⊆ Ω.interior := sdiff_subset
  have ho : IsOpen Ω.interior := by
    obtain ⟨ρ, hρ, hr, _⟩ := Ω.definingFunction
    rw [hr]
    exact isOpen_lt hρ.continuous continuous_const
  have hU : IsOpen U :=
    ho.sdiff (S.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall)
  unfold LpBound
  have huU : MemLp u 2 (volume.restrict U) := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨by simpa [exponent] using huU, ?_⟩
  by_cases hne : U.Nonempty
  · apply compactDuality hU hne (Ω.bounded.subset hsub) huU hB
    intro F hF
    have hs := hF.2.2 rfl
    have hsupport := (subset_tsupport F).trans hs
    have hμ : (bulk Ω).restrict U = volume.restrict U := by
      rw [bulk, Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hsub]
    have hi : (∫ x in U, inner ℝ (u x) (F x)) =
        ∫ x, inner ℝ (u x) (F x) ∂bulk Ω := by
      rw [← hμ, ← integral_indicator hU.measurableSet]
      congr 1
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · have hz : F x = 0 := Function.notMem_support.mp (fun h => hx (hsupport h))
        simp [hx, hz]
    have hn : normLp 2 (volume.restrict U) F = normLp 2 (bulk Ω) F := by
      simp only [← hμ, normLp, ← toReal_eLpNorm,
        eLpNorm_restrict_eq_of_support_subset hF.1.continuous.aestronglyMeasurable hsupport]
    rw [hi, hn]
    exact (htest F hF.1 hF.2.1 hs).2
  · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hne
    change normLp 2 (volume.restrict U) u ≤ B
    simpa [he, normLp] using hB

end BoundaryLayers
