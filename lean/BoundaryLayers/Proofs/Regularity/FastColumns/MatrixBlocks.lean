/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.Frame
import BoundaryLayers.Proofs.Regularity.FastColumns.Uniqueness

/-! Invariance in the centered coordinates and in the layer variables. -/

noncomputable section

open ContinuousLinearMap

namespace BoundaryLayers.FastColumns

variable {F Y H : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup H] [NormedSpace ℂ H]

@[expose] public def sandwich (p : H →L[ℂ] F) (i : Y →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (Y →L[ℂ] F) :=
  ((compL ℂ Y H F) p).comp ((compL ℂ Y H H).flip i)

public theorem norm_sandwich_le (p : H →L[ℂ] F) (i : Y →L[ℂ] H) :
    ‖sandwich p i‖ ≤ ‖p‖ * ‖i‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro M
  change ‖p.comp (M.comp i)‖ ≤ _
  calc
    _ ≤ ‖p‖ * ‖M.comp i‖ := opNorm_comp_le _ _
    _ ≤ ‖p‖ * (‖M‖ * ‖i‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

public theorem block_invariant (p : H →L[ℂ] F) (q : H →L[ℂ] Y)
    (i : F →L[ℂ] H) (j : Y →L[ℂ] H)
    (h : ∀ v, i (p v) + j (q v) = v)
    (M : H →L[ℂ] H) (X : F →L[ℂ] Y)
    (eqX : sandwich q i M + (sandwich q j M).comp X =
      X.comp (sandwich p i M + (sandwich p j M).comp X)) :
    let lift := i + j.comp X
    let g := sandwich p i M + (sandwich p j M).comp X
    M.comp lift = lift.comp g := by
  apply ContinuousLinearMap.ext
  intro f
  let v := M ((i + j.comp X) f)
  have hq : q v = X (p v) := by
    have he := congrArg (fun A : F →L[ℂ] Y => A f) eqX
    change q (M (i f)) + q (M (j (X f))) = X (p (M (i f)) + p (M (j (X f)))) at he
    change q (M (i f + j (X f))) = X (p (M (i f + j (X f))))
    simpa only [map_add] using he
  have h' := h v
  rw [hq] at h'
  change v = i (p (M (i f)) + p (M (j (X f)))) + j (X (p (M (i f)) + p (M (j (X f)))))
  simpa only [v, add_apply, comp_apply, map_add] using h'.symm

public theorem graph_in_frame (p : H →L[ℂ] F) (q : H →L[ℂ] Y)
    (i : F →L[ℂ] H) (j : Y →L[ℂ] H)
    (h : ∀ v, i (p v) + j (q v) = v)
    (M : H →L[ℂ] H) (lift : F →L[ℂ] H) (g : F →L[ℂ] F)
    (hp : ∀ f, p (lift f) = f) (hg : M.comp lift = lift.comp g) :
    let X := q.comp lift
    (sandwich q i M + (sandwich q j M).comp X = X.comp g) ∧
      (sandwich p i M + (sandwich p j M).comp X = g) := by
  have hl (f : F) : i f + j (q (lift f)) = lift f := by simpa only [hp] using h (lift f)
  have hm (f : F) : M (i f + j (q (lift f))) = lift (g f) := by
    rw [hl]
    exact congrArg (fun A : F →L[ℂ] H => A f) hg
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    change q (M (i f)) + q (M (j (q (lift f)))) = q (lift (g f))
    rw [← map_add, ← map_add, hm]
  · apply ContinuousLinearMap.ext
    intro f
    change p (M (i f)) + p (M (j (q (lift f)))) = g f
    rw [← map_add, ← map_add, hm, hp]

public theorem normalized_lifts_unique (p : H →L[ℂ] F) (q : H →L[ℂ] Y)
    (i : F →L[ℂ] H) (j : Y →L[ℂ] H)
    (h : ∀ v, i (p v) + j (q v) = v)
    (M : H →L[ℂ] H) (L L' : F →L[ℂ] H) (g g' : F →L[ℂ] F)
    (hp : ∀ f, p (L f) = f) (hp' : ∀ f, p (L' f) = f)
    (hg : M.comp L = L.comp g) (hg' : M.comp L' = L'.comp g')
    (T₀ : Y →L[ℂ] Y) {R : ℝ} (hR : 0 ≤ R)
    (hInv : ∀ A : F →L[ℂ] Y, ‖A‖ ≤ R * ‖T₀.comp A - A.comp g'‖)
    (hclose : R * ‖T₀ - (sandwich q j M - (q.comp L).comp (sandwich p j M))‖ < 1) :
    L = L' := by
  obtain ⟨h₁, h₂⟩ := graph_in_frame p q i j h M L g hp hg
  obtain ⟨h₁', h₂'⟩ := graph_in_frame p q i j h M L' g' hp' hg'
  have hd := graph_difference (sandwich p i M) (sandwich p j M) (sandwich q i M)
    (sandwich q j M) (q.comp L) (q.comp L') (by rw [h₂]; exact h₁) (by rw [h₂']; exact h₁')
  rw [h₂'] at hd
  have he := sub_eq_zero.mp (close_quotient_unique hR hInv hclose hd)
  apply ContinuousLinearMap.ext
  intro f
  have hh := congrArg (fun A : F →L[ℂ] Y => A f) he
  have hL := h (L f)
  have hL' := h (L' f)
  rw [hp] at hL
  rw [hp'] at hL'
  change q (L' f) = q (L f) at hh
  rw [hh] at hL'
  exact hL.symm.trans hL'

end BoundaryLayers.FastColumns
