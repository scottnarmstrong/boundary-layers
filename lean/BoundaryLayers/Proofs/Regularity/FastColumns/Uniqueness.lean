/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Abstract

/-! Uniqueness on overlaps for continued fast graphs. -/

noncomputable section

open ContinuousLinearMap

namespace BoundaryLayers.FastColumns

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

public theorem graph_difference (B : F →L[ℂ] F) (C : Y →L[ℂ] F) (D : F →L[ℂ] Y)
    (T : Y →L[ℂ] Y) (X X' : F →L[ℂ] Y)
    (hX : D + T.comp X = X.comp (B + C.comp X))
    (hX' : D + T.comp X' = X'.comp (B + C.comp X')) :
    (T - X.comp C).comp (X' - X) - (X' - X).comp (B + C.comp X') = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  have h₁ := congrArg (fun A : F →L[ℂ] Y => A f) hX
  have h₂ := congrArg (fun A : F →L[ℂ] Y => A f) hX'
  simp only [add_apply, comp_apply, map_add] at h₁ h₂
  simp only [sub_apply, comp_apply, add_apply, zero_apply, map_sub, map_add]
  have hdiff :
      T (X' f) - X' (B f) - X' (C (X' f)) -
        (T (X f) - X (B f) - X (C (X f))) = 0 := by
    calc
      _ = (D f + T (X' f) - (X' (B f) + X' (C (X' f)))) -
          (D f + T (X f) - (X (B f) + X (C (X f)))) := by abel
      _ = 0 := by rw [h₂, h₁, sub_self, sub_self, sub_self]
  calc
    _ = T (X' f) - X' (B f) - X' (C (X' f)) -
        (T (X f) - X (B f) - X (C (X f))) := by abel
    _ = 0 := hdiff

public theorem close_quotient_unique {T₀ T : Y →L[ℂ] Y} {g : F →L[ℂ] F}
    {Z : F →L[ℂ] Y} {R : ℝ} (hR : 0 ≤ R)
    (hInv : ∀ W : F →L[ℂ] Y, ‖W‖ ≤ R * ‖T₀.comp W - W.comp g‖)
    (hclose : R * ‖T₀ - T‖ < 1) (hZ : T.comp Z - Z.comp g = 0) :
    Z = 0 := by
  have he : T₀.comp Z - Z.comp g = (T₀ - T).comp Z := by
    have hh : T.comp Z = Z.comp g := sub_eq_zero.mp hZ
    apply ContinuousLinearMap.ext
    intro f
    simp only [sub_apply, comp_apply]
    have hv : T (Z f) = Z (g f) := congrArg (fun A : F →L[ℂ] Y => A f) hh
    rw [hv]
  have hb := (hInv Z).trans (mul_le_mul_of_nonneg_left
    (show ‖T₀.comp Z - Z.comp g‖ ≤ ‖T₀ - T‖ * ‖Z‖ by rw [he]; exact opNorm_comp_le _ _) hR)
  rw [← mul_assoc] at hb
  by_contra hn
  exact (not_lt_of_ge hb) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hclose)

end BoundaryLayers.FastColumns
