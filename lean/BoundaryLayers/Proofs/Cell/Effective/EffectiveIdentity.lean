/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Cell.Potentials

import BoundaryLayers.Proofs.Cell.PeriodicParts.Main

/-! Periodic tests and the adjoint effective tensor (SLN L840–850 and L1041–1078,
SZ17 L491–509). -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

namespace EffectiveCell

variable {d m : ℕ}

abbrev Index (d m : ℕ) := Fin d × Fin m

def grad (u : Field d m) (y : Point d) (a : Index d m) : ℝ :=
  derivCoord a.1 u y a.2

def unitGradient (b a : Index d m) : ℝ := if a = b then 1 else 0

def columnGrad (χ : Corrector d m) (b : Index d m) (y : Point d) (a : Index d m) : ℝ :=
  unitGradient b a + grad (χ b.1 b.2) y a

def columnFlux (A : Coeff d m) (χ : Corrector d m) (b a : Index d m) (y : Point d) : ℝ :=
  flux A (fun z => affine b.1 b.2 z + χ b.1 b.2 z) a.1 y a.2

def dot (P Q : Index d m → ℝ) : ℝ := ∑ a, P a * Q a

def applyTensor (H : Tensor d m) (P : Index d m → ℝ) (a : Index d m) : ℝ :=
  ∑ b, H a.1 b.1 a.2 b.2 * P b

theorem integrable_cell {E : Type*} [NormedAddCommGroup E]
    {f : Point d → E} (hf : Continuous f) : Integrable f (torus d) := by
  let e := PiLp.homeomorph (p := 2) (β := fun _ : Fin d => ℝ)
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply (hf.continuousOn.integrableOn_compact (μ := volume) (e.isCompact_preimage.mpr hc)).mono_set
  intro y hy i _
  exact ⟨(hy i).1, (hy i).2.le⟩

theorem continuous_grad {u : Field d m} (hu : ContDiff ℝ ∞ u) (a : Index d m) :
    Continuous (fun y => grad u y a) := by
  apply (EuclideanSpace.proj a.2).continuous.comp
  exact (hu.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const

private theorem affine_map (b : Index d m) :
    (affine b.1 b.2 : Field d m) =
      (EuclideanSpace.proj (𝕜 := ℝ) b.1).smulRight (basis b.2) := rfl

private theorem grad_corrected {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (b a : Index d m) (y : Point d) :
    grad (fun z => affine b.1 b.2 z + χ b.1 b.2 z) y a = columnGrad χ b y a := by
  classical
  have hf := ((EuclideanSpace.proj (𝕜 := ℝ) b.1).smulRight (basis b.2)).hasFDerivAt (x := y)
  rw [← affine_map b] at hf
  have hχ' := (hχ b.1 b.2).1.differentiable (by simp) y
  have hd := (hf.add hχ'.hasFDerivAt).fderiv
  change (fderiv ℝ (affine b.1 b.2 + χ b.1 b.2) y (basis a.1)) a.2 = _
  rw [hd]
  change (basis a.1 b.1 * basis b.2 a.2) + grad (χ b.1 b.2) y a = _
  unfold columnGrad unitGradient
  congr 1
  rcases a with ⟨i, α⟩
  rcases b with ⟨j, β⟩
  by_cases hij : i = j <;> by_cases hab : α = β <;>
    simp_all [basis, PiLp.single_apply, eq_comm]

theorem columnFlux_eq {A : Coeff d m} {χ : Corrector d m}
    (hχ : IsCorrector A χ) (b a : Index d m) (y : Point d) :
    columnFlux A χ b a y = applyTensor (A y) (columnGrad χ b y) a := by
  simp only [columnFlux, applyTensor, Fintype.sum_prod_type]
  change (∑ j, ∑ β, A y a.1 j a.2 β *
    grad (fun z => affine b.1 b.2 z + χ b.1 b.2 z) y (j, β)) = _
  simp_rw [grad_corrected hχ]

private theorem smooth_flux (hDefect : CellFluxDefect.Stmt) {A : Coeff d m}
    {χ : Corrector d m} (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (b : Index d m) (i : Fin d) :
    TorusSmooth (flux A (fun z => affine b.1 b.2 z + χ b.1 b.2 z) i) := by
  have h := ((hDefect d m A χ hA hχ b.1 b.2).1 i).1
  let C := vec (fun α => effective A χ i b.1 α b.2)
  have heq : flux A (fun z => affine b.1 b.2 z + χ b.1 b.2 z) i =
      fun y => fluxDefect A (effective A χ) χ i b.1 b.2 y + C := by
    funext y
    exact (sub_add_cancel _ _).symm
  rw [heq]
  exact ⟨h.1.add contDiff_const, fun y z => congrArg (· + C) (h.2 y z)⟩

theorem continuous_columnFlux (hDefect : CellFluxDefect.Stmt) {A : Coeff d m}
    {χ : Corrector d m} (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (b a : Index d m) : Continuous (columnFlux A χ b a) :=
  (EuclideanSpace.proj a.2).continuous.comp (smooth_flux hDefect hA hχ b a.1).1.continuous

theorem column_test (hDefect : CellFluxDefect.Stmt)
    {A : Coeff d m} {χ : Corrector d m} (hA : SmoothCoefficients A) (hχ : IsCorrector A χ)
    (b : Index d m) {v : Field d m} (hv : TorusSmooth v) :
    (∫ y, dot (grad v y) (fun a => columnFlux A χ b a y) ∂torus d) = 0 := by
  let F := flux A (fun z => affine b.1 b.2 z + χ b.1 b.2 z)
  have ibp i := TorusInnerIBP.proof d m v (F i) hv (smooth_flux hDefect hA hχ b i) i
  have hd y : ∑ i, derivCoord i (F i) y = 0 :=
    neg_eq_zero.mp ((hχ b.1 b.2).2.2.2.2 y)
  have hdots y : dot (grad v y) (fun a => columnFlux A χ b a y) =
      ∑ i, inner ℝ (derivCoord i v y) (F i y) := by
    simp only [dot, Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro α _
    exact mul_comm _ _
  simp_rw [hdots]
  rw [integral_finsetSum _ (fun i _ => (ibp i).1)]
  simp_rw [(ibp _).2.2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => (ibp i).2.1)]
  simp_rw [← inner_sum, hd, inner_zero_right]
  simp

private theorem insert_column (hDefect : CellFluxDefect.Stmt)
    {A B : Coeff d m} {χ ψ : Corrector d m} (hA : SmoothCoefficients A)
    (hχ : IsCorrector A χ) (hψ : IsCorrector B ψ) (b a : Index d m) :
    (∫ y, dot (columnGrad ψ a y) (fun c => columnFlux A χ b c y) ∂torus d) =
      effective A χ a.1 b.1 a.2 b.2 := by
  classical
  have hsplit y : dot (columnGrad ψ a y) (fun c => columnFlux A χ b c y) =
      columnFlux A χ b a y + dot (grad (ψ a.1 a.2) y) (fun c => columnFlux A χ b c y) := by
    simp only [dot, columnGrad, add_mul, Finset.sum_add_distrib, unitGradient, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hsplit]
  have htest : Continuous (fun y => dot (grad (ψ a.1 a.2) y) (fun c => columnFlux A χ b c y)) :=
    continuous_finsetSum _ fun c _ =>
      (continuous_grad (hψ a.1 a.2).1 c).mul (continuous_columnFlux hDefect hA hχ b c)
  rw [integral_add (integrable_cell (continuous_columnFlux hDefect hA hχ b a))
    (integrable_cell htest)]
  rw [column_test hDefect hA hχ b ⟨(hψ a.1 a.2).1, (hψ a.1 a.2).2.1⟩, add_zero]
  rfl

private theorem dot_adjoint (A : Coeff d m) (y : Point d) (P Q : Index d m → ℝ) :
    dot P (applyTensor (adjoint A y) Q) = dot Q (applyTensor (A y) P) := by
  simp only [dot, applyTensor, adjoint, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end EffectiveCell

open EffectiveCell

theorem CellAdjointEffective.of_inputs (hAdj : CellAdjointCoefficients.Stmt)
    (hDefect : CellFluxDefect.Stmt) : CellAdjointEffective.Stmt := by
  intro d m A χ χstar hA hχ hstar
  have hAstar := (hAdj d m 1 A).2.1 hA
  funext y j i
  ext β α
  change effective (adjoint A) χstar j i β α = effective A χ i j α β
  rw [← insert_column hDefect hAstar hstar hχ (i, α) (j, β),
    ← insert_column hDefect hA hχ hstar (j, β) (i, α)]
  simp_rw [columnFlux_eq hstar, columnFlux_eq hχ, dot_adjoint]

end BoundaryLayers
