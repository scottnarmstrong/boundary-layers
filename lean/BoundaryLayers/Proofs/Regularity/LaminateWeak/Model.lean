/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Phase
import BoundaryLayers.Proofs.Regularity.DenseKinks.SphereFlow

/-! The derivative of the laminate profile along spherical rotations. -/

open scoped RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.LaminateWeak

variable {d : ℕ}

def transverse (i : Fin d) : Point d →L[ℝ] Point d :=
  ContinuousLinearMap.id ℝ _ - (EuclideanSpace.proj i).smulRight (basis i)

theorem transverse_apply (i : Fin d) (x : Point d) :
    transverse i x = x - x i • basis i := rfl

private theorem transverse_coord (i k : Fin d) (x : Point d) :
    transverse i x k = if k = i then 0 else x k := by
  by_cases h : k = i <;> simp [transverse_apply, basis, h]

private theorem transverse_tangent {i k : Fin d} (hk : k ≠ i) (x : Point d) :
    transverse i (tangent x i k) = x i • basis k := by
  ext l
  by_cases hl : l = i
  · subst l
    simp [transverse_coord, basis, Ne.symm hk]
  · simp [transverse_coord, tangent, basis, hl]

theorem model_rotation_derivative {i j k : Fin d} (hj : j ≠ i) (hk : k ≠ i)
    {x : Point d} (hr : 0 < ‖transverse i x‖) :
    let r := ‖transverse i x‖
    HasDerivAt (fun t : ℝ =>
      let y := DenseKinks.sphereFlow i k t x
      y j * y k / ‖transverse i y‖)
      (x i * ((if j = k then x k else 0) / r + x j / r - x j * (x k)^2 / r^3)) 0 := by
  classical
  let y (t : ℝ) := DenseKinks.sphereFlow i k t x
  let r := ‖transverse i x‖
  have hy : y 0 = x := DenseKinks.sphereFlow_zero i k x
  have hd : HasDerivAt y (tangent x i k) 0 := by
    simpa only [DenseKinks.sphereFlow_zero] using DenseKinks.sphereFlow_hasDerivAt i k 0 x
  have hyproj (l : Fin d) (hl : l ≠ i) :
      HasDerivAt (fun t => y t l) (x i * (if l = k then 1 else 0)) 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt 0 hd
    simpa [tangent, basis, hl, Function.comp_def] using h
  have hP : HasDerivAt (fun t => transverse i (y t)) (x i • basis k) 0 := by
    simpa only [Function.comp_def, transverse_tangent hk] using
      (transverse i).hasFDerivAt.comp_hasDerivAt 0 hd
  have hs := hP.hasFDerivAt.norm_sq.hasDerivAt
  have hs' : HasDerivAt (fun t => ‖transverse i (y t)‖ ^ 2) (2 * (x i * x k)) 0 := by
    convert hs using 1
    simp [hy, innerSL_apply_apply, basis, EuclideanSpace.inner_single_right, transverse_coord, hk]
  have hpos : 0 < ‖transverse i (y 0)‖ ^ 2 := by rw [hy]; positivity
  have hn := hs'.sqrt hpos.ne'
  simp only [Real.sqrt_sq (norm_nonneg _), hy] at hn
  have hn' : HasDerivAt (fun t => ‖transverse i (y t)‖) (x i * x k / r) 0 := by
    convert hn using 1
    dsimp [r]
    ring
  have hs0 : ‖transverse i (y 0)‖ ≠ 0 := by rw [hy]; exact hr.ne'
  have hquot := ((hyproj j hj).mul (hyproj k hk)).div hn' hs0
  simp only [Pi.mul_apply, hy] at hquot
  convert hquot using 1
  split_ifs <;> (dsimp [r]; field_simp [hr.ne']; try ring)

theorem model_rotation_sum {i j : Fin d} (hj : j ≠ i) {x : Point d}
    (hr : 0 < ‖transverse i x‖) :
    (∑ k ∈ Finset.univ.erase i,
      deriv (fun t : ℝ => let y := DenseKinks.sphereFlow i k t x
        y j * y k / ‖transverse i y‖) 0) =
      x i * ((d : ℝ) - 1) * (x j / ‖transverse i x‖) := by
  classical
  let r := ‖transverse i x‖
  have hrsq : (∑ k ∈ Finset.univ.erase i, (x k) ^ 2) = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [transverse_coord, ite_true, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  have hcard : ((Finset.univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d))
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  have hfirst : (∑ k ∈ Finset.univ.erase i, (if j = k then x k else 0) / r) = x j / r := by
    rw [← Finset.sum_div, Finset.sum_eq_single_of_mem j hjmem]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      exact ite_eq_right (Ne.symm hk)
  have hlast : (∑ k ∈ Finset.univ.erase i, x j * (x k)^2 / r^3) = x j * r ^ 2 / r ^ 3 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hrsq]
  calc
    _ = ∑ k ∈ Finset.univ.erase i,
        x i * ((if j = k then x k else 0) / r + x j / r - x j * (x k)^2 / r^3) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact (model_rotation_derivative hj (Finset.ne_of_mem_erase hk) hr).deriv
    _ = x i * ((x j / r) + ((d : ℝ) - 1) * (x j / r) - x j * r ^ 2 / r ^ 3) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hfirst, hlast, Finset.sum_const, nsmul_eq_mul, hcard]
    _ = _ := by
      field_simp [show r ≠ 0 from hr.ne']
      ring

end BoundaryLayers.LaminateWeak
