/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Kink.Cells
public import BoundaryLayers.Statements.Kink.Profiles
import BoundaryLayers.Proofs.Cell.Effective.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! Explicit laminate columns, NOTE §7; cell normalization and flux
averaging as in SZ17 L491–509. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

private theorem profile_smul (i : Fin d) (f : ℝ → ℝ) :
    Kink.profile i f = fun y => f (y i) • basis (0 : Fin 1) := by
  funext y
  apply PiLp.ext
  intro a
  have ha : a = 0 := Subsingleton.elim _ _
  subst a
  simp [Kink.profile, vec, basis]

private theorem profile_deriv (i j : Fin d) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (y : Point d) :
    derivCoord j (Kink.profile i f) y =
      (deriv f (y i) * basis j i) • basis (0 : Fin 1) := by
  rw [profile_smul]
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) i
  have hd := (hf (y i)).hasDerivAt.comp_hasFDerivAt y P.hasFDerivAt
  have hh := hd.smul_const (basis (0 : Fin 1))
  change fderiv ℝ (fun z => (f ∘ P) z • basis (0 : Fin 1)) y (basis j) = _
  rw [hh.fderiv]
  rfl

private theorem affine_deriv (k j : Fin d) (β : Fin 1) (y : Point d) :
    derivCoord j (affine k β) y = basis j k • basis β := by
  let L := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) k).smulRight (basis β)
  change fderiv ℝ L y (basis j) = _
  rw [L.fderiv]
  rfl

private theorem profile_smooth (i : Fin d) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Kink.profile i f) := by
  rw [profile_smul]
  exact (hf.comp (EuclideanSpace.proj i).contDiff).smul (contDiff_const (c := basis (0 : Fin 1)))

private def columns (i : Fin d) (f : ℝ → ℝ) : Corrector d 1 :=
  fun k _ => if k = i then Kink.profile i f else 0

private theorem column_flux (i k l : Fin d) (β : Fin 1) (f : ℝ → ℝ) (h : ℝ)
    (hp : Kink.Primitive f h) (ha : ∀ r, (49 / 50 : ℝ) ≤ Kink.scalar r) :
    flux (Kink.isotropic (fun y : Point d => Kink.scalar (y i)))
      (fun y => affine k β y + columns i f k β y) l =
    if l = k then
      if k = i then (fun _ => h • basis 0) else Kink.profile i Kink.scalar
    else 0 := by
  classical
  have hb : β = 0 := Subsingleton.elim _ _
  subst β
  have hsm : ContDiff ℝ ∞ (columns i f k 0) := by
    by_cases hk : k = i
    · simpa [columns, hk] using profile_smooth i f hp.1
    · rw [columns, ite_eq_right hk]
      exact contDiff_const
  have haf : Differentiable ℝ (affine k (0 : Fin 1)) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) k).smulRight (basis (0 : Fin 1))).differentiable
  funext y
  apply PiLp.ext
  intro α
  have hα : α = 0 := Subsingleton.elim _ _
  subst α
  change (∑ j, ∑ γ, Kink.isotropic (fun y : Point d => Kink.scalar (y i)) y l j 0 γ *
    (derivCoord j (fun y : Point d => affine k (0 : Fin 1) y + columns i f k 0 y) y : Value 1) γ) = _
  have hadd (j : Fin d) :
      derivCoord j (fun y => affine k 0 y + columns i f k 0 y) y =
        derivCoord j (affine k 0) y + derivCoord j (columns i f k 0) y := by
    simp [derivCoord, fderiv_fun_add (haf y) (hsm.differentiable (by simp) y)]
  simp only [Fin.sum_univ_one, Kink.isotropic, Matrix.ite_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.zero_apply, ite_eq_left, smul_eq_mul, mul_one, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ l), hadd, affine_deriv]
  by_cases hk : k = i
  · subst k
    simp only [columns, ite_true, profile_deriv i l f (hp.1.differentiable (by simp))]
    by_cases hl : l = i
    · subst l
      have hn : Kink.scalar (y i) ≠ 0 := by have := ha (y i); linarith
      simp [basis, hp.2.2.2.2.2.1, PiLp.add_apply]
      field_simp
    · simp [basis, hl, Ne.symm hl]
  · simp only [columns, ite_eq_right hk, derivCoord]
    by_cases hl : l = k
    · subst l
      simp [basis, Kink.profile, vec]
    · simp [hl, Ne.symm hl, basis]

private theorem columns_corrector (i : Fin d) (f : ℝ → ℝ) (h : ℝ)
    (hp : Kink.Primitive f h) (hc : KinkCoefficient.Stmt)
    (hav : KinkCoordinateAverage.Stmt) :
    IsCorrector (Kink.isotropic (fun y : Point d => Kink.scalar (y i))) (columns i f) := by
  classical
  intro k β
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hk : k = i
    · simpa [columns, hk] using profile_smooth i f hp.1
    · rw [columns, ite_eq_right hk]
      exact contDiff_const
  · intro y z
    by_cases hk : k = i
    · simp only [columns, ite_eq_left hk]
      have he : f ((y + lattice z) i) = f (y i) := by
        simpa [lattice, vec] using hp.2.1.int_mul (z i) (y i)
      simp only [Kink.profile, he]
    · simp [columns, hk]
  · by_cases hk : k = i
    · rw [columns, ite_eq_left hk, profile_smul]
      exact (hav i f hp.1.continuous).1.smul_const _
    · simp [columns, hk]
  · by_cases hk : k = i
    · rw [columns, ite_eq_left hk, profile_smul, average, integral_smul_const]
      change average (fun y : Point d => f (y i)) • basis (0 : Fin 1) = 0
      rw [(hav i f hp.1.continuous).2, hp.2.2.1, zero_smul]
    · simp [columns, hk, average]
  · intro y
    unfold ellipticOp
    apply neg_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro l _
    rw [column_flux i k l β f h hp (fun r => (hc.1 r).1)]
    by_cases hl : l = k
    · subst l
      by_cases hk : k = i
      · simp [hk, derivCoord]
      · rw [ite_eq_left rfl, ite_eq_right hk, profile_deriv i k Kink.scalar
          (hc.2.1.differentiable (by simp))]
        simp [basis, hk]
    · simp [hl, derivCoord]

private theorem scalar_average (i : Fin d) (hav : KinkCoordinateAverage.Stmt)
    (ht : KinkTrigAverage.Stmt) :
    average (fun y : Point d => Kink.scalar (y i)) = 1 := by
  let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
  have hcos : Continuous Kink.cosine := by
    unfold Kink.cosine
    fun_prop
  have hi := (hav i Kink.cosine hcos).1
  unfold average Kink.scalar
  rw [integral_add (integrable_const 1) (hi.div_const 50), integral_div]
  change (∫ _ : Point d, (1 : ℝ) ∂torus d) +
    average (fun y : Point d => Kink.cosine (y i)) / 50 = 1
  rw [(ht i).2.1]
  simp

/-- Using the normalized columns of SZ17 L491–509. -/
public theorem KinkCells.of_inputs (hc : KinkCoefficient.Stmt)
    (hav : KinkCoordinateAverage.Stmt) (ht : KinkTrigAverage.Stmt) : KinkCells.Stmt := by
  classical
  intro d i f h hp
  let A := Kink.isotropic (fun y : Point d => Kink.scalar (y i))
  obtain ⟨he, hs, ha⟩ := hc.2.2.2 i
  change Elliptic (49 / 50) A at he
  change SmoothCoefficients A at hs
  change adjoint A = A at ha
  obtain ⟨χ, χstar, H, hcells, _⟩ := CellHasCells.proof d 1 (49 / 50) A he hs
  have hC : IsCorrector A (columns i f) := columns_corrector i f h hp hc hav
  have hχ := hcells.2.2.1 (columns i f) hC
  have hχstar := hcells.2.2.2.1 (columns i f) (by rw [ha]; exact hC)
  subst χ
  subst χstar
  refine ⟨columns i f, H, hcells, ?_, ?_⟩
  · intro k β
    rfl
  · intro k l
    have hH := hcells.2.2.2.2.2.2.1
    rw [hH]
    ext α β
    have hα : α = 0 := Subsingleton.elim _ _
    have hβ : β = 0 := Subsingleton.elim _ _
    subst α
    subst β
    change average (fun y => flux A (fun z => affine l 0 z + columns i f l 0 z) k y 0) = _
    unfold A
    rw [column_flux i l k 0 f h hp (fun r => (hc.1 r).1)]
    let : IsProbabilityMeasure (torus d) := ⟨(TorusQuotientMeasure.proof d).2⟩
    by_cases hkl : k = l
    · subst l
      by_cases hki : k = i
      · subst k
        simp [basis, average]
      · simpa [hki, Kink.profile, vec] using scalar_average i hav ht
    · simp [hkl, average]

end BoundaryLayers
