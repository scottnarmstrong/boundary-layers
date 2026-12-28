/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.KernelExpansion.Taylor
public import BoundaryLayers.Defs.Main.Geometry

/-! The derivatives in the normal as functions of the other variable. -/

open Set
open scoped ContDiff Nat

namespace BoundaryLayers.KernelExpansion

variable {G W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {d : ℕ}

/-- The product of coordinates, as a multilinear form. -/
noncomputable def coordForm {i : ℕ} (σ : Fin i → Fin d) : ContinuousMultilinearMap ℝ (fun _ : Fin i => Point d) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin i) ℝ).compContinuousLinearMap
    fun k => EuclideanSpace.proj (σ k)

private theorem norm_coordForm {i : ℕ} (σ : Fin i → Fin d) : ‖coordForm σ‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [one_mul]
  change ‖∏ k, m k (σ k)‖ ≤ ∏ k, ‖m k‖
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => PiLp.norm_apply_le (m k) (σ k)

private noncomputable def formMap {i : ℕ} (σ : Fin i → Fin d) :
    W →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin i => Point d) W :=
  LinearMap.mkContinuous
    { toFun := fun w => (coordForm σ).smulRight w
      map_add' := fun a b => by ext m; simp
      map_smul' := fun c a => by
        ext m
        simp [smul_smul, mul_comm] }
    1 fun w => by
      change ‖(coordForm σ).smulRight w‖ ≤ 1 * ‖w‖
      rw [ContinuousMultilinearMap.norm_smulRight]
      exact mul_le_mul_of_nonneg_right (norm_coordForm σ) (norm_nonneg _)

private theorem norm_formMap {i : ℕ} (σ : Fin i → Fin d) : ‖formMap (W := W) σ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The unit vectors. -/
@[expose] public noncomputable def unit (j : Fin d) : Point d := EuclideanSpace.single j 1

private theorem norm_unit (j : Fin d) : ‖unit j‖ = 1 := by
  simp [unit]

private theorem form_expansion {i : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin i => Point d) W) :
    M = ∑ σ : Fin i → Fin d, formMap σ (M fun k => unit (σ k)) := by
  ext m
  have hm : m = fun k => ∑ j : Fin d, m k j • unit j := by
    funext k
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (m k)
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    exact h.symm
  rw [sum_apply]
  conv_lhs => rw [hm]
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [M.map_smul_univ]
  rfl

/-- The derivative in the normal of a smooth function of two variables is smooth in the second
variable, with derivatives bounded by those of the function. -/
public theorem slice_bound {F : Point d × G → W} {Ω : Set (Point d × G)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (x : Point d) {U : Set G} (hU : IsOpen U)
    (hUΩ : ∀ y ∈ U, (x, y) ∈ Ω) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun y => iteratedFDeriv ℝ i (fun z => F (z, y)) x) U ∧
      ∀ j, ∀ y ∈ U, ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ i (fun z => F (z, y)) x) y‖ ≤
        (d : ℝ) ^ i * ‖iteratedFDeriv ℝ (i + j) F (x, y)‖ := by
  let m (σ : Fin i → Fin d) : Fin i → Point d × G := fun k => (unit (σ k), 0)
  let H (σ : Fin i → Fin d) : Point d × G → W := fun z => iteratedFDeriv ℝ i F z (m σ)
  let L := ContinuousLinearMap.inr ℝ (Point d) G
  let H' (σ : Fin i → Fin d) : Point d × G → W := fun z => H σ ((x, 0) + z)
  let Ω' : Set (Point d × G) := (fun z => (x, 0) + z) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
  have hH' (σ) : ContDiffOn ℝ ∞ (H' σ) Ω' :=
    (eval_contDiffOn hΩ hF i (m σ)).comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  have hL : IsOpen (L ⁻¹' Ω') := hΩ'.preimage L.continuous
  have he : ∀ y : G, (x, 0) + L y = (x, y) := fun y => by simp [L]
  have hUL : U ⊆ L ⁻¹' Ω' := fun y hy => by change (x, 0) + L y ∈ Ω; rw [he]; exact hUΩ y hy
  have hHL (σ) : ContDiffOn ℝ ∞ (H' σ ∘ L) (L ⁻¹' Ω') :=
    (hH' σ).comp L.contDiff.contDiffOn (mapsTo_preimage _ _)
  have heq : EqOn (fun y => iteratedFDeriv ℝ i (fun z => F (z, y)) x)
      (fun y => ∑ σ : Fin i → Fin d, formMap σ ((H' σ ∘ L) y)) U := by
    intro y hy
    change iteratedFDeriv ℝ i (fun z => F (z, y)) x = _
    rw [form_expansion (iteratedFDeriv ℝ i (fun z => F (z, y)) x)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [slice_eq hΩ hF x y (hUΩ y hy)]
    simp only [Function.comp_apply, H', H, he]
    rfl
  have hsm (σ) : ContDiffOn ℝ ∞ (fun y => formMap σ ((H' σ ∘ L) y)) U :=
    (formMap (W := W) σ).contDiff.comp_contDiffOn ((hHL σ).mono hUL)
  refine ⟨(ContDiffOn.sum fun σ _ => hsm σ).congr heq, fun j y hy => ?_⟩
  have hev : (fun y => iteratedFDeriv ℝ i (fun z => F (z, y)) x) =ᶠ[nhds y]
      fun y => ∑ σ : Fin i → Fin d, formMap σ ((H' σ ∘ L) y) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) heq
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun σ _ => ((hsm σ).contDiffAt (hU.mem_nhds hy)).of_le (mod_cast le_top)]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ σ : Fin i → Fin d,
      ‖iteratedFDeriv ℝ j (fun y => formMap σ ((H' σ ∘ L) y)) y‖ ≤
        ‖iteratedFDeriv ℝ (i + j) F (x, y)‖ := by
    intro σ
    have hHLat : ContDiffAt ℝ ∞ (H' σ ∘ L) y := (hHL σ).contDiffAt (hL.mem_nhds (hUL hy))
    refine ((formMap (W := W) σ).norm_iteratedFDeriv_comp_left hHLat (mod_cast le_top)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_formMap σ)).trans ?_
    have htm : L y ∈ Ω' := hUL hy
    have h' := L.iteratedFDerivWithin_comp_right (f := H' σ) (s := Ω') (hH' σ) hΩ'.uniqueDiffOn
      hL.uniqueDiffOn (x := y) htm (i := j) (mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j hL (show y ∈ L ⁻¹' Ω' from htm),
      iteratedFDerivWithin_of_isOpen j hΩ' htm] at h'
    rw [h']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : (∏ _ : Fin j, ‖L‖) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ (Point d) G)
    refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_
    have hHj : iteratedFDeriv ℝ j (H' σ) (L y) = iteratedFDeriv ℝ j (H σ) (x, y) := by
      rw [show H' σ = fun z => H σ ((x, 0) + z) from rfl, iteratedFDeriv_comp_add_left, he]
    rw [hHj]
    refine (eval_bound hΩ hF i (m σ) j (x, y) (hUΩ y hy)).trans ?_
    refine mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun k _ => ?_)
    simp [m, Prod.norm_def, norm_unit]
  refine (Finset.sum_le_sum fun σ _ => hb σ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]

end BoundaryLayers.KernelExpansion
