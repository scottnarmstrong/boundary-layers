/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Kernel
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Matrix contraction and the lattice majorant for the local form. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.LocalForm

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem matrix_contract_bound (A : Vec (I × J)) (v : Vec J) :
    ‖vec (fun i => ∑ j, A (i, j) * v j)‖ ≤ ‖A‖ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq A,
    EuclideanSpace.real_norm_sq_eq v, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The Euclidean matrix contraction has bilinear norm at most one. -/
@[expose] public def matrixContract : Vec (I × J) →L[ℝ] Vec J →L[ℝ] Vec I :=
  (LinearMap.mk₂ ℝ (fun A v => vec fun i => ∑ j, A (i, j) * v j)
    (fun A A' v => by
      ext i
      simp [vec, add_mul, Finset.sum_add_distrib])
    (fun c A v => by
      ext i
      simp [vec, mul_assoc, Finset.mul_sum])
    (fun A v v' => by
      ext i
      simp [vec, mul_add, Finset.sum_add_distrib])
    (fun c A v => by
      ext i
      simp [vec, mul_left_comm, Finset.mul_sum])).mkContinuous₂ 1
    (fun A v => by
      change ‖vec (fun i => ∑ j, A (i, j) * v j)‖ ≤ 1 * ‖A‖ * ‖v‖
      simpa only [one_mul] using matrix_contract_bound A v)

public theorem matrixContract_norm : ‖matrixContract (I := I) (J := J)‖ ≤ 1 := by
  unfold matrixContract
  exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The inverse power of the height is summable over primitive vectors. -/
public theorem summable_height (d : ℕ) :
    Summable (fun k : {k : Fin d → ℤ // PrimitiveVector k} => (‖lattice k.1‖ ^ (d + 2))⁻¹) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L : Submodule ℤ (Point d) := Submodule.span ℤ (Set.range b)
  let e (z : Fin d → ℤ) : L := ZSpan.floor b (lattice z)
  have hre (z : Fin d → ℤ) (i : Fin d) : b.repr (e z : Point d) i = (z i : ℝ) := by
    rw [ZSpan.repr_floor_apply]
    simp [b, lattice, vec]
  have he (z : Fin d → ℤ) : (e z : Point d) = lattice z := by
    apply b.ext_elem
    intro i
    rw [hre]
    simp [b, lattice, vec]
  have hinj : Function.Injective e := by
    intro z w h
    funext i
    exact Int.cast_injective (α := ℝ) (by rw [← hre z i, h, hre])
  have hr : (-(d + 2 : ℕ) : ℝ) < - (Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L]
    simp
  have hprim : Function.Injective
      (Subtype.val : {k : Fin d → ℤ // PrimitiveVector k} → Fin d → ℤ) := Subtype.val_injective
  have hs := (ZLattice.summable_norm_rpow L _ hr).comp_injective (hinj.comp hprim)
  convert hs using 1
  funext k
  rw [Function.comp_apply, Function.comp_apply,
    ← show ‖(e k.1 : Point d)‖ = ‖e k.1‖ from rfl, he,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]

end BoundaryLayers.LocalForm
