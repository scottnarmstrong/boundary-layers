/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Coordinates
import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Derivatives of solutions restricted to tangential position and depth. -/

open Set Filter ContinuousLinearMap
open scoped Topology

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

public theorem reduced_fderiv {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n e : Point d} {f : Point d → U} {x : Point d}
    (hx : inner ℝ n x < 0)
    (hf : DifferentiableAt ℝ f (slowPoint n e (slowCoordinates n e x)))
    (h : EqOn f (f ∘ slowPoint n e ∘ slowCoordinates n e) {y | inner ℝ n y < 0})
    (v : Point d) :
    fderiv ℝ f x v =
      inner ℝ e v • fderiv ℝ f (slowPoint n e (slowCoordinates n e x)) e +
      inner ℝ n v • fderiv ℝ f (slowPoint n e (slowCoordinates n e x)) n := by
  have ho : IsOpen {y | inner ℝ n y < 0} := isOpen_lt (innerSL ℝ n).continuous continuous_const
  have heq : f =ᶠ[𝓝 x] (f ∘ slowPoint n e ∘ slowCoordinates n e) :=
    h.eventuallyEq_of_mem (ho.mem_nhds hx)
  have hd := hf.hasFDerivAt.comp x ((slowPoint n e).comp (slowCoordinates n e)).hasFDerivAt
  rw [heq.fderiv_eq]
  change fderiv ℝ (f ∘ ⇑((slowPoint n e).comp (slowCoordinates n e))) x v = _
  rw [hd.fderiv]
  simp only [comp_apply, slowCoordinates_apply, slowPoint_apply,
    neg_smul, sub_neg_eq_add, map_add, map_smul, map_smul]

public theorem derivative_invariant {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n e : Point d} {f : Point d → U} {x z : Point d}
    (hx : inner ℝ n x < 0) (hzN : inner ℝ n z = 0) (hzE : inner ℝ e z = 0)
    (hf : DifferentiableAt ℝ f (x + z))
    (h : ∀ x z, inner ℝ n x < 0 → inner ℝ n z = 0 → inner ℝ e z = 0 → f (x + z) = f x) :
    fderiv ℝ f (x + z) = fderiv ℝ f x := by
  have ho : IsOpen {y | inner ℝ n y < 0} := isOpen_lt (innerSL ℝ n).continuous continuous_const
  have heq : (fun y => f (y + z)) =ᶠ[𝓝 x] f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact h y z hy hzN hzE
  have hd := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const z)
  change HasFDerivAt (fun y => f (y + z))
    ((fderiv ℝ f (x + z)).comp (ContinuousLinearMap.id ℝ _)) x at hd
  rw [← heq.fderiv_eq, hd.fderiv, comp_id]

public theorem projection_derivative_of_invariant {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n e : Point d} (hn : ‖n‖ = 1)
    (he : ‖e‖ = 1) (hne : inner ℝ n e = 0) {f : Point d → U}
    (hD : ∀ x, inner ℝ n x < 0 → DifferentiableAt ℝ f x)
    (hi : ∀ x z, inner ℝ n x < 0 → inner ℝ n z = 0 → inner ℝ e z = 0 → f (x + z) = f x)
    {x : Point d} (hx : inner ℝ n x < 0) (v : Point d) :
    fderiv ℝ f x v = inner ℝ e v • fderiv ℝ f x e + inner ℝ n v • fderiv ℝ f x n := by
  have hprojN (y : Point d) :
      inner ℝ n (slowPoint n e (slowCoordinates n e y)) = inner ℝ n y := by
    rw [normal_slowPoint hn hne]
    exact neg_neg _
  have hprojE (y : Point d) :
      inner ℝ e (slowPoint n e (slowCoordinates n e y)) = inner ℝ e y := tangent_slowPoint he hne _
  have heq : EqOn f (f ∘ slowPoint n e ∘ slowCoordinates n e) {x | inner ℝ n x < 0} := by
    intro y hy
    let z := slowPoint n e (slowCoordinates n e y)
    have hzN : inner ℝ n (y - z) = 0 := by rw [inner_sub_right, hprojN, sub_self]
    have hzE : inner ℝ e (y - z) = 0 := by rw [inner_sub_right, hprojE, sub_self]
    have h := hi z (y - z) ((hprojN y).trans_lt hy) hzN hzE
    change f y = f z
    rwa [show z + (y - z) = y by abel] at h
  let y := slowPoint n e (slowCoordinates n e x)
  have hred := reduced_fderiv hx (hD y ((hprojN x).trans_lt hx)) heq v
  have hzN : inner ℝ n (x - y) = 0 := by rw [inner_sub_right, hprojN, sub_self]
  have hzE : inner ℝ e (x - y) = 0 := by rw [inner_sub_right, hprojE, sub_self]
  have hyx : y + (x - y) = x := by abel
  have hi' := derivative_invariant ((hprojN x).trans_lt hx) hzN hzE
    (hD _ (by rw [hyx]; exact hx)) hi
  rw [hyx] at hi'
  change fderiv ℝ f x v =
    inner ℝ e v • fderiv ℝ f y e + inner ℝ n v • fderiv ℝ f y n at hred
  simpa only [hi'] using hred

public theorem slowSolution_projection_derivative {H : Tensor d m} {k : PhaseMode d}
    {e : Point d} {w : Field d m} (hw : SlowSolution H k e w) (hk : k ≠ 0)
    (he : ‖e‖ = 1) (hne : inner ℝ (direction k) e = 0) {x : Point d}
    (hx : inner ℝ (direction k) x < 0) (v : Point d) :
    fderiv ℝ w x v =
      inner ℝ e v • fderiv ℝ w x e +
      inner ℝ (direction k) v • fderiv ℝ w x (direction k) := by
  refine projection_derivative_of_invariant (Ball.direction_unit hk) he hne
    (fun x hx => ?_) (fun x z hx hzN hzE => hw.invariant x z hx.le hzN hzE) hx v
  obtain ⟨U, ho, hsub, hU⟩ := hw.smooth
  exact (hU.contDiffAt (ho.mem_nhds (hsub hx.le))).differentiableAt (by simp)

end BoundaryLayers.SlowSolutionProof
