/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Lift.Reconstruction.Reconstruction

/-! Smooth face outputs, SZ17 L570–605, L1234–1253 and SZ16 L2261–2266. -/

open Set
open scoped ContDiff BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

public theorem phaseFaceSmooth {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) : TorusSmooth (fun y => v (y, 0)) :=
  ⟨sliceSmooth hv.1 le_rfl, hv.2.1 0 le_rfl⟩

private theorem faceDerivPeriodic {n : Point d} {v : LiftFunction d m}
    (hv : LiftClass n v) : Periodic (fun θ => fderiv ℝ v (θ, 0)) := by
  intro θ k
  let c : Point d × ℝ := (lattice k, 0)
  have he : EqOn (fun y => v (y + c)) v (cylinder d) := by
    rintro ⟨y, t⟩ ht
    simpa [c] using hv.2.1 t ht y k
  have hθ : (θ, (0 : ℝ)) ∈ cylinder d := (le_refl (0 : ℝ))
  have hθ' : (θ, (0 : ℝ)) + c ∈ cylinder d := by change 0 ≤ 0 + 0; simp
  have h₁ : DifferentiableAt ℝ (fun y => v (y + c)) (θ, 0) :=
    ((smoothNear_at hv.1 hθ').differentiableAt (by simp)).comp (θ, 0)
      (differentiableAt_id.add_const c)
  have h₂ := (smoothNear_at hv.1 hθ).differentiableAt (by simp)
  have h := fderivWithin_congr' (𝕜 := ℝ) he hθ
  rw [fderivWithin_eq_fderiv (cylinder_uniqueDiff d _ hθ) h₁,
    fderivWithin_eq_fderiv (cylinder_uniqueDiff d _ hθ) h₂, fderiv_comp_add_right] at h
  simpa [c] using h

public theorem PhaseFaceJet.proof : PhaseFaceJet.Stmt := by
  intro d m A n v hA hv
  have hd (j : Fin d) : TorusSmooth (fun y => liftDeriv n j v (y, 0)) :=
    ⟨sliceSmooth (smoothNear_direction hv.1 _) le_rfl, fun θ k =>
      congrArg (fun D => D (project n (basis j), -n j)) (faceDerivPeriodic hv θ k)⟩
  have hf (i : Fin d) : TorusSmooth (fun y => liftFlux A n v i (y, 0)) := by
    constructor
    · apply (contDiff_piLp 2).2
      intro α
      change ContDiff ℝ ∞ (fun y => ∑ j, ∑ β,
        A (y - (0 : ℝ) • n) i j α β * liftDeriv n j v (y, 0) β)
      simp only [zero_smul, sub_zero]
      exact ContDiff.sum fun j _ => ContDiff.sum fun β _ =>
        (hA.2 i j α β).mul ((contDiff_piLp 2).1 (hd j).1 β)
    · intro θ k
      simp only [liftFlux, zero_smul, sub_zero, hA.1 θ k, (hd _).2 θ k]
  constructor
  · constructor
    · exact ContDiff.sum fun i _ => (contDiff_const (c := n i)).smul (hf i).1
    · intro θ k
      simp only [traceFlux, dataFaceFlux, (hf _).2 θ k]
  · have ht := phaseFaceSmooth hv
    constructor
    · apply (contDiff_piLp 2).2
      intro a
      exact (contDiff_piLp 2).1
        ((ht.1.fderiv_right (by simp)).clm_apply contDiff_const) a.2.2
    · intro θ k
      have he : (fun y => v (y + lattice k, 0)) = (fun y => v (y, 0)) :=
        funext fun y => ht.2 y k
      have hp : fderiv ℝ (fun y => v (y, 0)) (θ + lattice k) =
          fderiv ℝ (fun y => v (y, 0)) θ := by
        rw [← fderiv_comp_add_right, he]
      simp only [traceTangents, hp]

end BoundaryLayers
