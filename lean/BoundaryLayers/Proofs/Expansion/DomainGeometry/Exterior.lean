/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
public import BoundaryLayers.Proofs.Expansion.Collar.Main

/-! The uniform exterior ball property of a smooth domain, at all radii. Expansion paper, Section 4. -/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.SmoothDomain

variable {d : ℕ}

/-- Small radii: a ball of radius `r / 2` centred on the outward normal misses the closure. -/
private theorem exterior_ball_small {Ω : SmoothDomain d} (col : Collar Ω) {p : Point d}
    (hp : p ∈ Ω.boundary) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ col.radius) :
    ∃ c : Point d, ball c (r / 2) ⊆ ball p r \ closure Ω.interior := by
  set c : Point d := p - (-(r / 2)) • Ω.normal p with hc
  have hs : |(-(r / 2))| = r / 2 := by rw [abs_neg, abs_of_pos (by linarith)]
  have hcp : Dist.dist c p = r / 2 := by
    rw [hc, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Collar.norm_normal_of_mem hp, mul_one, Real.norm_eq_abs, hs]
  have hρ := col.radius_pos
  have hmem : c ∈ thickening (2 * col.radius) Ω.boundary :=
    mem_thickening_iff.2 ⟨p, hp, by rw [hcp]; linarith⟩
  have hdepth : col.depth c = -(r / 2) :=
    (col.inverse p hp (-(r / 2)) (by rw [hs]; linarith)).2
  have hinf : infDist c Ω.boundary = r / 2 := by
    rw [← col.abs_depth_eq_infDist hmem, hdepth, hs]
  have hci : c ∉ Ω.interior := fun h => by
    have := (col.coordinates c hmem).2.2.2.1 h
    linarith
  have hcbd : c ∉ Ω.boundary := fun h => by
    rw [infDist_zero_of_mem h] at hinf
    linarith
  have hcc : c ∉ closure Ω.interior := fun h => hcbd (by
    change c ∈ frontier Ω.interior
    rw [(Collar.isOpen_domain Ω).frontier_eq]
    exact ⟨h, hci⟩)
  have hcover : ball c (r / 2) ⊆ Ω.interior ∪ (closure Ω.interior)ᶜ := by
    intro y hy
    by_cases hi : y ∈ Ω.interior
    · exact Or.inl hi
    · refine Or.inr fun hyc => ?_
      have hb : y ∈ Ω.boundary := by
        change y ∈ frontier Ω.interior
        rw [(Collar.isOpen_domain Ω).frontier_eq]
        exact ⟨hyc, hi⟩
      have h1 := infDist_le_dist_of_mem (x := c) hb
      rw [hinf, dist_comm] at h1
      exact (mem_ball.1 hy).not_ge h1
  have hsub : ball c (r / 2) ⊆ (closure Ω.interior)ᶜ := by
    rcases (convex_ball c (r / 2)).isPreconnected.subset_or_subset (Collar.isOpen_domain Ω)
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcover
      with h | h
    · exact (hci (h (mem_ball_self (by linarith)))).elim
    · exact h
  refine ⟨c, fun y hy => ⟨?_, hsub hy⟩⟩
  have := mem_ball.1 hy
  exact mem_ball.2 (by linarith [dist_triangle y c p])

/-- Exterior ball property: there is `θ > 0` such that every ball of radius `r` around a boundary point contains a ball
of radius `θ r` outside of the closure of the domain. Expansion paper, Section 4. -/
public theorem exists_exterior_ball (Ω : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ p ∈ Ω.boundary, ∀ r : ℝ, 0 < r →
      ∃ c : Point d, ball c (θ * r) ⊆ ball p r \ closure Ω.interior := by
  obtain ⟨col⟩ := Expansion.CollarExists.proof Ω hd
  have hρ := col.radius_pos
  obtain ⟨M, hM⟩ := Ω.bounded.subset_closedBall (0 : Point d)
  have hMc : closure Ω.interior ⊆ closedBall (0 : Point d) M :=
    closure_minimal hM isClosed_closedBall
  set R : ℝ := max col.radius (8 * max M 1) with hR
  have hRρ : col.radius ≤ R := le_max_left _ _
  have hR0 : 0 < R := hρ.trans_le hRρ
  refine ⟨min (1 / 4) (col.radius / (2 * R)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, fun p hp r hr => ?_⟩
  set θ := min (1 / 4 : ℝ) (col.radius / (2 * R)) with hθ
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθR : θ ≤ col.radius / (2 * R) := min_le_right _ _
  by_cases h1 : r ≤ col.radius
  · obtain ⟨c, hc⟩ := exterior_ball_small col hp hr h1
    refine ⟨c, (ball_subset_ball ?_).trans hc⟩
    nlinarith only [hθ4, hr]
  by_cases h2 : r < R
  · obtain ⟨c, hc⟩ := exterior_ball_small col hp hρ le_rfl
    refine ⟨c, (ball_subset_ball ?_).trans (hc.trans
      (sdiff_subset_sdiff_left (ball_subset_ball (not_le.1 h1).le)))⟩
    calc θ * r ≤ col.radius / (2 * R) * R := by
          exact mul_le_mul hθR h2.le hr.le (by positivity)
      _ = col.radius / 2 := by field_simp
  · have h8 : 8 * max M 1 ≤ r := (le_max_right _ _).trans (not_lt.1 h2)
    have hM1 : M ≤ max M 1 := le_max_left _ _
    have h1M : (1 : ℝ) ≤ max M 1 := le_max_right _ _
    have h0 : 0 < d := by omega
    set e : Point d := EuclideanSpace.single ⟨0, h0⟩ (1 : ℝ) with he
    have hen : ‖e‖ = 1 := by simp [he]
    set c : Point d := p + (r / 2) • e with hc
    have hcp : Dist.dist c p = r / 2 := by
      rw [hc, dist_eq_norm, add_sub_cancel_left, norm_smul, hen, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have hsub : ball c (r / 4) ⊆ ball p r \ closure Ω.interior := by
      intro y hy
      have hy' := mem_ball.1 hy
      refine ⟨mem_ball.2 (by linarith [dist_triangle y c p]), fun hyc => ?_⟩
      have hpc : p ∈ closure Ω.interior := frontier_subset_closure hp
      have h3 := mem_closedBall.1 (hMc hyc)
      have h4 := mem_closedBall.1 (hMc hpc)
      have h5 := dist_triangle_right y p 0
      have h6 := dist_triangle c y p
      rw [dist_comm c y] at h6
      linarith
    refine ⟨c, (ball_subset_ball ?_).trans hsub⟩
    nlinarith only [hθ4, hr]

end BoundaryLayers.SmoothDomain
