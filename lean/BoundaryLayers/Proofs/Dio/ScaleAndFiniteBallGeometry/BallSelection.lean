/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.Cover
public import BoundaryLayers.Statements.Dio.Normals
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The ball construction in PROOF §6.4, based on
SZ16 L2722–2737 and replacing the triadic cover of AKMP L550–682. -/

namespace BoundaryLayers

open Metric Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The upper certificate bound in SZ16 L2722–2728 makes each price at least `h`. -/
public theorem DioScaleFacts.of_inputs (hk : DioKappaFacts.Stmt (d := d)) :
    DioScaleFacts.Stmt (d := d) := by
  classical
  intro Ω good h hh hgood
  let G := {z ∈ boundary Ω ∩ good | 0 < boundaryKappa Ω z}
  let cost (x z : Point d) := h / boundaryKappa Ω z + dist x z
  let prices (x : Point d) := cost x '' G
  let a := dioScale Ω good h
  change LipschitzWith 1 a ∧ (∀ x, h ≤ a x) ∧
    (∀ z ∈ boundary Ω ∩ good, 0 < boundaryKappa Ω z → a z ≤ h / boundaryKappa Ω z) ∧
    ∀ x, ∃ z ∈ boundary Ω ∩ good,
      dist x z ≤ 2 * a x ∧ h ≤ 2 * a x * boundaryKappa Ω z
  have hG : G.Nonempty := by
    obtain ⟨z, hz, hkz⟩ := hgood
    exact ⟨z, hz, hkz⟩
  have hnonempty (x : Point d) : (prices x).Nonempty := hG.image _
  have hlower (x : Point d) : h ∈ lowerBounds (prices x) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzbd : z ∈ boundary Ω := hz.1.1
    have hkz : boundaryKappa Ω z ≤ 1 := by
      simpa only [boundaryKappa, ite_eq_left hzbd] using (hk.2.1 (Ω.normal z)).2
    have hdiv : h ≤ h / boundaryKappa Ω z :=
      (le_div_iff₀ hz.2).2 (mul_le_of_le_one_right hh.le hkz)
    exact hdiv.trans (le_add_of_nonneg_right dist_nonneg)
  have hbdd (x : Point d) : BddBelow (prices x) := ⟨h, hlower x⟩
  have hle (x : Point d) : h ≤ a x := le_csInf (hnonempty x) (hlower x)
  have htest (x z : Point d) (hz : z ∈ G) : a x ≤ cost x z :=
    csInf_le (hbdd x) ⟨z, hz, rfl⟩
  have hdiff (x y : Point d) : a x - a y ≤ dist x y := by
    have hxy : a x - dist x y ≤ a y := by
      apply le_csInf (hnonempty y)
      rintro _ ⟨z, hz, rfl⟩
      have htriangle := dist_triangle x y z
      have hbound := htest x z hz
      dsimp only [cost] at hbound ⊢
      linarith
    linarith
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr ?_, hle, ?_, ?_⟩
  · intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hdiff y x, dist_comm y x], hdiff x y⟩
  · intro z hz hkz
    simpa only [cost, dist_self, add_zero] using htest z z ⟨hz, hkz⟩
  · intro x
    have hlt : a x < 2 * a x := by linarith [hle x]
    obtain ⟨_, ⟨z, hz, rfl⟩, hzlt⟩ := (csInf_lt_iff (hbdd x) (hnonempty x)).mp hlt
    change h / boundaryKappa Ω z + dist x z < 2 * a x at hzlt
    exact ⟨z, hz.1, by linarith [div_nonneg hh.le hz.2.le],
      (div_le_iff₀ hz.2).mp (by linarith [dist_nonneg (x := x) (y := z)])⟩

private theorem finite_of_compact_of_separated {S P : Set (Point d)} {r : ℝ}
    (hS : IsCompact S) (hPS : P ⊆ S) (hr : 0 < r)
    (hsep : P.Pairwise fun x y => r ≤ dist x y) : P.Finite := by
  let U (x : S) := ball (x : Point d) (r / 3)
  have hcover : S ⊆ ⋃ x, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by positivity)⟩
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  have hfinite : (⋃ t ∈ T, P ∩ U t).Finite := by
    refine T.finite_toSet.biUnion fun t _ => Set.Subsingleton.finite ?_
    intro x hx y hy
    by_contra hne
    have hx' : dist x (t : Point d) < r / 3 := mem_ball.mp hx.2
    have hy' : dist y (t : Point d) < r / 3 := mem_ball.mp hy.2
    have htriangle := dist_triangle_right x y (t : Point d)
    linarith [hsep hx.1 hy.1 hne]
  refine hfinite.subset fun x hx => ?_
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hT (hPS hx))
  exact mem_iUnion₂.mpr ⟨t, ht, hx, hxt⟩

/-- The positive lower radius makes the selected Vitali family finite. -/
public theorem DioBallSelect.proof : DioBallSelect.Stmt (d := d) := by
  classical
  intro S a h M hS hh ha
  obtain ⟨P, hPS, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id (fun x => a x / 100)
      (M / 100) (fun x hx => by linarith [(ha x hx).2]) 4 (by norm_num)
  have hpos {x} (hx : x ∈ S) : 0 < a x / 100 := by linarith [(ha x hx).1]
  have hsep : P.Pairwise fun x y => h / 100 ≤ dist x y := by
    intro x hx y hy hne
    by_contra! hlt
    have hyx : y ∈ ball x (a x / 100) := by
      rw [mem_ball, dist_comm]
      linarith [(ha x (hPS hx)).1]
    exact Set.disjoint_left.mp (hdisj hx hy hne) hyx (mem_ball_self (hpos (hPS hy)))
  have hP := finite_of_compact_of_separated hS hPS (by positivity) hsep
  refine ⟨hP.toFinset, ?_⟩
  rw [hP.coe_toFinset]
  refine ⟨hPS, hdisj, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hcover x hx
  refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  have hmem := hxy (mem_ball_self (hpos hx))
  change x ∈ ball y (4 * (a y / 100)) at hmem
  have hradius : 4 * (a y / 100) = a y / 25 := by ring
  rwa [hradius] at hmem

private theorem card_le_of_ball_packing (P : Finset (Point d)) (z : Point d)
    (r : ℝ) (hr : 0 < r)
    (hdisj : (P : Set (Point d)).PairwiseDisjoint (fun x => ball x r))
    (hsub : (⋃ x ∈ P, ball x r) ⊆ ball z (200 * r)) :
    P.card ≤ 200 ^ d := by
  let μ : Measure (Point d) := Measure.addHaar
  have hcount : μ (⋃ x ∈ P, ball x r) = (P.card : ℝ≥0∞) * μ (ball 0 r) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    simp only [μ.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul]
  have hlarge : μ (ball z (200 * r)) = ((200 ^ d : ℕ) : ℝ≥0∞) * μ (ball 0 r) := by
    rw [μ.addHaar_ball_mul_of_pos z (by norm_num : (0 : ℝ) < 200) r,
      finrank_euclideanSpace_fin]
    simp
  have hle := measure_mono (μ := μ) hsub
  rw [hcount, hlarge] at hle
  have hpos : μ (ball 0 r) ≠ 0 := (measure_ball_pos μ 0 hr).ne'
  have hfin : μ (ball 0 r) ≠ ∞ := measure_ball_lt_top.ne
  exact_mod_cast (ENNReal.mul_le_mul_iff_left hpos hfin).1 hle

/-- Lipschitz comparability of meeting footprints gives a uniform packing bound. -/
public theorem DioBallOverlap.proof : DioBallOverlap.Stmt (d := d) := by
  classical
  refine ⟨200 ^ d, pow_pos (by decide) _, ?_⟩
  intro S a ha hpos hdisj
  have hcompare : ∀ x ∈ S, ∀ y ∈ S,
      (ball x (a x / 5) ∩ ball y (a y / 5)).Nonempty → a x ≤ 2 * a y := by
    intro x hx y hy hmeet
    have hdist := dist_lt_add_of_nonempty_ball_inter_ball hmeet
    have hlip := lipschitzWith_iff_dist_le_mul.mp ha x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    have hdiff := (le_abs_self (a x - a y)).trans hlip
    linarith [hpos y hy]
  refine ⟨hcompare, fun z => ?_⟩
  let P := S.filter fun x => z ∈ ball x (a x / 5)
  change P.card ≤ 200 ^ d
  rcases P.eq_empty_or_nonempty with hP | ⟨x₀, hx₀⟩
  · simp [hP]
  have hx₀' := Finset.mem_filter.mp hx₀
  let u := a x₀
  have hu : 0 < u := hpos x₀ hx₀'.1
  have hscales {x} (hx : x ∈ P) : u / 2 ≤ a x ∧ a x ≤ 2 * u := by
    have hx' := Finset.mem_filter.mp hx
    exact ⟨(div_le_iff₀ (by norm_num)).2
        (by simpa only [mul_comm] using hcompare x₀ hx₀'.1 x hx'.1 ⟨z, hx₀'.2, hx'.2⟩),
      hcompare x hx'.1 x₀ hx₀'.1 ⟨z, hx'.2, hx₀'.2⟩⟩
  have hr : 0 < u / 200 := by positivity
  apply card_le_of_ball_packing P z (u / 200) hr
  · intro x hx y hy hne
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    exact (hdisj hx'.1 hy'.1 hne).mono
      (ball_subset_ball (by linarith [(hscales (Finset.mem_coe.mp hx)).1]))
      (ball_subset_ball (by linarith [(hscales (Finset.mem_coe.mp hy)).1]))
  · refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    have hxz := Metric.mem_ball.mp (Finset.mem_filter.mp hx).2
    rw [dist_comm x z]
    linarith [(hscales hx).2]

end BoundaryLayers
