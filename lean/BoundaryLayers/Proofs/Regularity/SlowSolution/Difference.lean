/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones

/-! Taking differences of slow solutions. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

private theorem flux_smoothOn {H : Tensor d m} {U : Set (Point d)} (ho : IsOpen U)
    {f : Field d m} (hf : ContDiffOn ℝ ∞ f U) (i : Fin d) :
    ContDiffOn ℝ ∞ (flux (fun _ => H) f i) U := by
  apply (contDiffOn_piLp 2).mpr
  intro α
  change ContDiffOn ℝ ∞ (fun x => ∑ j, ∑ β, H i j α β * fderiv ℝ f x (basis j) β) U
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun β _ =>
    contDiffOn_const.mul ?_
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (basis j)) U :=
    (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  exact (EuclideanSpace.proj β).contDiff.comp_contDiffOn hd

private theorem flux_sub_at {H : Tensor d m} {w w' : Field d m} {x : Point d}
    (hw : DifferentiableAt ℝ w x) (hw' : DifferentiableAt ℝ w' x) (i : Fin d) :
    flux (fun _ => H) (fun y => w y - w' y) i x =
      flux (fun _ => H) w i x - flux (fun _ => H) w' i x := by
  ext α
  change (∑ j, ∑ β, H i j α β * fderiv ℝ (w - w') x (basis j) β) = _
  rw [fderiv_sub hw hw']
  simp only [sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rfl

public theorem slowSolution_sub {H : Tensor d m} {k : PhaseMode d} {e : Point d}
    {w w' : Field d m} (hw : SlowSolution H k e w) (hw' : SlowSolution H k e w') :
    SlowSolution H k e (fun x => w x - w' x) ∧
      ∀ x, inner ℝ (direction k) x ≤ 0 →
        conormal (fun _ => H) (direction k) (fun y => w y - w' y) x =
          conormal (fun _ => H) (direction k) w x - conormal (fun _ => H) (direction k) w' x := by
  obtain ⟨U, hU, hs, hF⟩ := hw.smooth
  obtain ⟨V, hV, hs', hF'⟩ := hw'.smooth
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hw₁ : ContDiffOn ℝ ∞ w W := hF.mono Set.inter_subset_left
  have hw₂ : ContDiffOn ℝ ∞ w' W := hF'.mono Set.inter_subset_right
  have hwmem (x : Point d) (hx : inner ℝ (direction k) x ≤ 0) : x ∈ W := ⟨hs hx, hs' hx⟩
  have hfl (i : Fin d) : EqOn (flux (fun _ => H) (fun y => w y - w' y) i)
      (flux (fun _ => H) w i - flux (fun _ => H) w' i) W := by
    intro x hx
    exact flux_sub_at ((hw₁.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      ((hw₂.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i
  refine ⟨⟨⟨W, hW, fun x hx => hwmem x hx, hw₁.sub hw₂⟩, ?_, ?_,
    fun x z hx hz hz' => by rw [hw.invariant x z hx hz hz', hw'.invariant x z hx hz hz'],
    fun x hx => by rw [hw.periodic x hx, hw'.periodic x hx]⟩, ?_⟩
  · obtain ⟨B, hB⟩ := hw.bounded
    obtain ⟨B', hB'⟩ := hw'.bounded
    exact ⟨B + B', fun x hx => (norm_sub_le _ _).trans (add_le_add (hB x hx) (hB' x hx))⟩
  · intro x hx
    have hxW := hwmem x hx.le
    have hD (i : Fin d) : derivCoord i (flux (fun _ => H) (fun y => w y - w' y) i) x =
        derivCoord i (flux (fun _ => H) w i) x - derivCoord i (flux (fun _ => H) w' i) x := by
      unfold derivCoord
      rw [((hfl i).eventuallyEq_of_mem (hW.mem_nhds hxW)).fderiv_eq,
        fderiv_sub (((flux_smoothOn hW hw₁ i).contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp))
          (((flux_smoothOn hW hw₂ i).contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)),
        sub_apply]
    have h : ellipticOp (fun _ => H) (fun y => w y - w' y) x =
        ellipticOp (fun _ => H) w x - ellipticOp (fun _ => H) w' x := by
      simp only [ellipticOp, hD, Finset.sum_sub_distrib]
      abel
    rw [h, hw.equation x hx, hw'.equation x hx, sub_self]
  · intro x hx
    have heq (i : Fin d) := hfl i (hwmem x hx)
    simp only [conormal, heq, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

end BoundaryLayers.SlowSolutionProof
