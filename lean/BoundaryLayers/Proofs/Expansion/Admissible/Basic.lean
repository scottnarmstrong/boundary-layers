/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts

/-! Facts for the choice of the pieces: the normal is Lipschitz on the boundary, and the supports of
the weights lie in the boundary. Expansion paper, proof of Proposition 2.2. -/

open Set Filter Metric
open scoped ContDiff Topology

namespace BoundaryLayers.Admissible

variable {d : ℕ} {Ω : SmoothDomain d}

/-- The outer normal is Lipschitz on the boundary. -/
public theorem exists_lipschitz_normal (col : Collar Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ Ω.boundary, ∀ p' ∈ Ω.boundary,
      ‖Ω.normal p - Ω.normal p'‖ ≤ L * dist p p' := by
  obtain ⟨C, hC⟩ := col.exists_bound_normalField 1
  have hr := col.radius_pos
  refine ⟨max (max C 0) (2 / col.radius), le_max_of_le_left (le_max_right _ _),
    fun p hp p' hp' => ?_⟩
  rcases lt_or_ge (dist p p') col.radius with h | h
  · have hsub : ball p col.radius ⊆ thickening col.radius Ω.boundary :=
      ball_subset_thickening hp _
    have h2 : thickening col.radius Ω.boundary ⊆ thickening (2 * col.radius) Ω.boundary :=
      thickening_mono (by linarith) _
    have key := (convex_ball p col.radius).norm_image_sub_le_of_norm_fderiv_le
      (f := col.normalField) (C := max C 0) (x := p') (y := p)
      (fun x hx => (col.contDiffAt_normalField (h2 (hsub hx))).differentiableAt (by simp))
      (fun x hx => by
        have := hC x (hsub hx)
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _))
      (mem_ball'.2 h) (mem_ball_self hr)
    simp only [Collar.normalField, col.foot_of_mem_boundary hp, col.foot_of_mem_boundary hp'] at key
    rw [← dist_eq_norm p p'] at key
    exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have h1 : ‖Ω.normal p - Ω.normal p'‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Collar.norm_normal_of_mem hp, Collar.norm_normal_of_mem hp']
      norm_num
    have h2 : 2 ≤ 2 / col.radius * dist p p' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

/-- The closed support of a weight lies in the boundary. -/
public theorem closure_weight_subset (w : Point d → ℝ) :
    closure {p ∈ Ω.boundary | w p ≠ 0} ⊆ Ω.boundary :=
  closure_minimal (fun _ h => h.1) isClosed_frontier

/-- A support with diameter at most `r` around `c` stays in the closed ball. -/
public theorem dist_le_of_mem_closure_weight {w : Point d → ℝ} {c p : Point d} {r : ℝ}
    (h : ∀ p' ∈ Ω.boundary, w p' ≠ 0 → dist c p' ≤ r)
    (hp : p ∈ closure {p ∈ Ω.boundary | w p ≠ 0}) : dist c p ≤ r := by
  have : closure {p ∈ Ω.boundary | w p ≠ 0} ⊆ closedBall c r :=
    closure_minimal (fun x hx => mem_closedBall'.2 (h x hx.1 hx.2)) isClosed_closedBall
  exact mem_closedBall'.1 (this hp)

end BoundaryLayers.Admissible
