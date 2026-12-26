/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Cells
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Regularity of the coefficient and the inputs.
The coefficient conditions are SZ16 L132–145 and SZ17 L157–175.
The input conditions are AKMP L186–196. -/

@[expose] public section

open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

private theorem isotropic_energy {d : ℕ} (a : Point d → ℝ) (y : Point d)
    (ξ : Fin d → Fin 1 → ℝ) :
    energyForm (Kink.isotropic a) y ξ = a y * gradientNormSq ξ := by
  classical
  unfold energyForm gradientNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_one]
  rw [Finset.sum_eq_single i]
  · simp [Kink.isotropic, pow_two]
    ring
  · intro j _ hji
    simp [Kink.isotropic, Ne.symm hji]
  · simp

/-- The laminate is smooth, periodic, elliptic and self-adjoint. -/
theorem KinkCoefficient.proof : KinkCoefficient.Stmt := by
  have hb (r : ℝ) : (49 / 50 : ℝ) ≤ Kink.scalar r ∧ Kink.scalar r ≤ 51 / 50 := by
    unfold Kink.scalar Kink.cosine
    constructor <;> linarith [Real.neg_one_le_cos (2 * Real.pi * r),
      Real.cos_le_one (2 * Real.pi * r)]
  have hs : ContDiff ℝ ∞ Kink.scalar := by
    unfold Kink.scalar Kink.cosine
    exact contDiff_const.add
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 50)
  have hp : Function.Periodic Kink.scalar 1 := by
    intro r
    unfold Kink.scalar Kink.cosine
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  refine ⟨hb, hs, hp, ?_⟩
  intro d i
  dsimp only
  refine ⟨⟨by norm_num, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro y ξ
    rw [isotropic_energy]
    have hn : 0 ≤ gradientNormSq ξ :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun α _ => sq_nonneg _
    exact ⟨mul_le_mul_of_nonneg_right (hb (y i)).1 hn,
      mul_le_mul_of_nonneg_right ((hb (y i)).2.trans (by norm_num)) hn⟩
  · intro y z
    have he : Kink.scalar ((y + lattice z) i) = Kink.scalar (y i) := by
      simpa [lattice, vec] using (hp.int_mul (z i)) (y i)
    funext k l
    simp only [Kink.isotropic, he]
  · intro k l α β
    have hab : α = β := Subsingleton.elim _ _
    subst β
    by_cases h : k = l
    · simp only [Kink.isotropic, h, ite_true, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact hs.comp (contDiff_piLp_apply (i := i) 2)
    · simpa [Kink.isotropic, h] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Point d => (0 : ℝ)))
  · funext y k l
    ext α β
    have hab : α = β := Subsingleton.elim _ _
    subst β
    by_cases h : k = l
    · subst l
      simp [adjoint, Kink.isotropic]
    · simp [adjoint, Kink.isotropic, h, Ne.symm h]

/-- The single-entry Dirichlet and Neumann data are smooth and periodic. -/
theorem KinkInputSmooth.proof : KinkInputSmooth.Stmt := by
  intro d i j gD gN hD hN
  have hs : ContDiff ℝ ∞ Kink.sine := by
    unfold Kink.sine
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hp : Function.Periodic Kink.sine 1 := by
    intro r
    unfold Kink.sine
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hc : ContDiff ℝ ∞ (fun z : Point d × Point d => Kink.sine (z.2 i)) :=
    hs.comp ((contDiff_piLp_apply (i := i) 2).comp contDiff_snd)
  have hper (y : Point d) (z : Fin d → ℤ) :
      Kink.sine ((y + lattice z) i) = Kink.sine (y i) := by
    simpa [lattice, vec] using (hp.int_mul (z i)) (y i)
  constructor
  · constructor
    · apply (contDiff_piLp 2).2
      intro α
      simpa only [hD, Kink.profile, vec] using hc
    · intro x y z
      change gD (x, y + lattice z) = gD (x, y)
      rw [hD, hD]
      ext α
      exact hper y z
  · constructor
    · apply (contDiff_piLp 2).2
      intro a
      by_cases h : a.1 = i ∧ a.2.1 = j
      · simpa only [hN, h, and_self, ite_true] using hc
      · simpa only [hN, h, ite_false] using
          (contDiff_const : ContDiff ℝ ∞ (fun _ : Point d × Point d => (0 : ℝ)))
    · intro x y z
      ext a
      simp only [hN, hper]

end BoundaryLayers
