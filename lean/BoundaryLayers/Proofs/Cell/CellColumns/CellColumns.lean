/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Correctors
public import BoundaryLayers.Statements.Cell.Solve
public import BoundaryLayers.Statements.Cell.Torus
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Affine cell columns and adjoint coefficients. SZ16 L486–507, SZ17 L491–509,
SLN L746–774 and L840–866. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

private theorem cellDerivs_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Point d → E} (hu : ContDiff ℝ ∞ u) (w : List (Fin d)) (x : Point d) :
    cellDerivs w u x = iteratedFDeriv ℝ w.length u x (fun j => basis (w.get j)) := by
  induction w generalizing x with
  | nil => simp [cellDerivs, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    simp only [cellDerivs, List.length_cons, derivCoord]
    rw [show cellDerivs w u = (fun y =>
      iteratedFDeriv ℝ w.length u y (fun j => basis (w.get j))) from funext ih]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length u) x :=
      (hu.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).differentiableAt
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    rfl

private theorem coefficientWordBound (representative : TorusCellRepresentative.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A) {s : ℕ} {M : ℝ}
    (hM : CoefficientBound s M A) (i j : Fin d) (α β : Fin m)
    (w : List (Fin d)) (hw : w.length ≤ s) (x : Point d) :
    ‖cellDerivs w (fun y => A y i j α β) x‖ ≤ M := by
  obtain ⟨y, hy, z, rfl⟩ := representative d x
  let a : Point d → ℝ := fun t => A t i j α β
  have shift : (fun t => a (t + lattice z)) = a :=
    funext fun t => congrArg (fun B => B i j α β) (hA.1 t z)
  change ‖cellDerivs w a (y + lattice z)‖ ≤ M
  rw [cellDerivs_eq_iterated (hA.2 i j α β), ← iteratedFDeriv_comp_add_right, shift]
  calc
    _ ≤ ‖iteratedFDeriv ℝ w.length a y‖ := by
      simpa [basis, PiLp.norm_single] using
        (iteratedFDeriv ℝ w.length a y).le_opNorm (fun t => basis (w.get t))
    _ ≤ M := hM w.length hw y hy i j α β

private theorem cellDerivs_component {u : Field d m} (hu : ContDiff ℝ ∞ u)
    (w : List (Fin d)) (x : Point d) (α : Fin m) :
    cellDerivs w u x α = cellDerivs w (fun y => u y α) x := by
  let p : Value m →L[ℝ] ℝ := EuclideanSpace.proj α
  have hp : ContDiff ℝ ∞ (fun y => u y α) := p.contDiff.comp hu
  rw [cellDerivs_eq_iterated hu, cellDerivs_eq_iterated hp]
  have h := p.iteratedFDeriv_comp_left (x := x) hu.contDiffAt
    (i := w.length) (WithTop.coe_le_coe.mpr (le_of_lt (ENat.natCast_lt_top _)))
  exact (congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin w.length => Point d) ℝ =>
    f (fun j => basis (w.get j))) h).symm

private theorem affine_deriv (k j : Fin d) (β : Fin m) (x : Point d) :
    derivCoord j (affine k β) x = basis j k • basis β := by
  let L : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  change fderiv ℝ L x (basis j) = _
  rw [L.fderiv]
  rfl

private theorem affine_flux_component (A : Coeff d m) (i k : Fin d) (α β : Fin m)
    (x : Point d) : flux A (affine k β) i x α = A x i k α β := by
  classical
  simp only [flux, vec, PiLp.toLp_apply, affine_deriv, PiLp.smul_apply, smul_eq_mul,
    basis, PiLp.single_apply]
  simp [mul_ite, eq_comm]

private theorem affine_flux_smooth {A : Coeff d m} (hA : SmoothCoefficients A)
    (i k : Fin d) (β : Fin m) : TorusSmooth (flux A (affine k β) i) := by
  refine ⟨contDiff_piLp' 2 ?_, ?_⟩
  · intro α
    simpa only [affine_flux_component] using hA.2 i k α β
  · intro y z
    ext α
    simp only [affine_flux_component]
    exact congrArg (fun B => B i k α β) (hA.1 y z)

private theorem flux_smooth {A : Coeff d m} (hA : SmoothCoefficients A)
    {u : Field d m} (hu : ContDiff ℝ ∞ u) (i : Fin d) : ContDiff ℝ ∞ (flux A u i) := by
  apply contDiff_piLp' 2
  intro α
  change ContDiff ℝ ∞ (fun x => ∑ j, ∑ β, A x i j α β * derivCoord j u x β)
  refine ContDiff.sum (fun j _ => ContDiff.sum (fun β _ => (hA.2 i j α β).mul ?_))
  have hderiv : ContDiff ℝ ∞ (derivCoord j u) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp hderiv

private theorem flux_add (A : Coeff d m) {u v : Field d m}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin d) :
    flux A (fun x => u x + v x) i = fun x => flux A u i x + flux A v i x := by
  funext x
  ext α
  simp only [flux, vec, PiLp.toLp_apply, derivCoord,
    fderiv_fun_add (hu x) (hv x), add_apply, PiLp.add_apply,
    mul_add, Finset.sum_add_distrib]

/-- The affine flux appears on the right with positive divergence. SLN L746–774. -/
public theorem CellAffineReduction.proof : CellAffineReduction.Stmt := by
  intro d m A hA k β
  refine ⟨fun i => affine_flux_smooth hA i k β, ?_⟩
  intro u hu x
  have ha : Differentiable ℝ (affine k β) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)).differentiable
  have hsum (i : Fin d) :
      derivCoord i (flux A (fun y => affine k β y + u y) i) x =
      derivCoord i (flux A (affine k β) i) x + derivCoord i (flux A u i) x := by
    have hP := (affine_flux_smooth hA i k β).1.differentiable (by simp) x
    have hU := (flux_smooth hA hu.1 i).differentiable (by simp) x
    rw [flux_add A ha (hu.1.differentiable (by simp))]
    simp only [derivCoord, fderiv_fun_add hP hU, add_apply]
  simp only [ellipticOp, cellDiv, hsum, Finset.sum_add_distrib, neg_add_rev, sub_eq_add_neg]

private theorem adjoint_energy (A : Coeff d m) (y : Point d) (ξ : Fin d → Fin m → ℝ) :
    energyForm (adjoint A) y ξ = energyForm A y ξ := by
  unfold energyForm
  simp only [adjoint, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  ring

/-- Simultaneously transpose the spatial and system indices. SZ17 L505–509. -/
public theorem CellAdjointCoefficients.proof : CellAdjointCoefficients.Stmt := by
  intro d m ell A
  refine ⟨?_, ?_, ?_⟩
  · intro hA
    exact ⟨hA.1, fun y ξ => by simpa only [adjoint_energy] using hA.2 y ξ⟩
  · intro hA
    exact ⟨fun y z => congrArg (fun B i j => (B j i).transpose) (hA.1 y z),
      fun i j α β => hA.2 j i β α⟩
  · intro k M hA r hr y hy i j α β
    exact hA r hr y hy j i β α

private theorem zero_cellUnknown : CellUnknown (0 : Field d m) := by
  refine ⟨⟨contDiff_const, fun _ _ => rfl⟩, integrable_zero _ _ _, ?_⟩
  simp [average]

/-- Assemble the normalized periodic solutions column by column. SZ16 L486–499. -/
public theorem CellCorrectors.of_inputs (solve : TorusPeriodicSolve.Stmt)
    (unique : TorusPeriodicUnique.Stmt) : CellCorrectors.Stmt := by
  intro d m ell A hell hA
  have hex (j : Fin d) (β : Fin m) : ∃ u : Field d m, CellUnknown u ∧
      ∀ x, ellipticOp A u x = cellDiv (flux A (affine j β)) x := by
    simpa only [Pi.zero_apply, add_zero] using
      solve d m ell A (flux A (affine j β)) 0 hell hA
        (CellAffineReduction.proof d m A hA j β).1 zero_cellUnknown
  choose χ hχ using hex
  refine ⟨χ, ?_, ?_⟩
  · intro j β
    obtain ⟨⟨hs, hp⟩, hi, hm⟩ := (hχ j β).1
    refine ⟨hs, hp, hi, hm, fun x => ?_⟩
    rw [(CellAffineReduction.proof d m A hA j β).2 (χ j β) ⟨hs, hp⟩ x,
      (hχ j β).2 x, sub_self]
  · intro ψ hψ
    funext j β
    obtain ⟨hs, hp, hi, hm, heq⟩ := hψ j β
    refine unique d m ell A (ψ j β) (χ j β) hell hA
      ⟨⟨hs, hp⟩, hi, hm⟩ (hχ j β).1 (fun x => ?_)
    rw [(hχ j β).2 x]
    exact sub_eq_zero.mp
      (((CellAffineReduction.proof d m A hA j β).2 (ψ j β) ⟨hs, hp⟩ x).symm.trans (heq x))

private theorem affine_flux_jet (representative : TorusCellRepresentative.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A) {s : ℕ} {M : ℝ}
    (hM : CoefficientBound s M A) (hM₀ : 0 ≤ M) (i j : Fin d) (β : Fin m) :
    CellJetBound s (Real.sqrt m * M) (flux A (affine j β) i) := by
  intro w hw x
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hM₀, ← Real.sqrt_mul (Nat.cast_nonneg m)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin m, M ^ 2 := by
      apply Finset.sum_le_sum
      intro α _
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [cellDerivs_component (affine_flux_smooth hA i j β).1]
      simpa only [affine_flux_component] using
        coefficientWordBound representative hA hM i j α β w hw x
    _ = (m : ℝ) * M ^ 2 := by simp

private theorem zero_cellJet {s : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    CellJetBound s B (0 : Field d m) := by
  have hzero (w : List (Fin d)) : cellDerivs w (0 : Field d m) = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [cellDerivs, ih]
      funext x
      simp [derivCoord]
  intro w _ x
  simpa only [hzero, Pi.zero_apply, norm_zero] using hB

/-- Estimate each normalized column using the coefficient column as divergence data.
The constant is uniform over tensors with the prescribed coefficient bound. -/
public theorem CellCorrectorBounds.of_inputs (representative : TorusCellRepresentative.Stmt)
    (bounds : TorusPeriodicBounds.Stmt) : CellCorrectorBounds.Stmt := by
  intro d m k ell M hell hM₀
  obtain ⟨C, hC, estimate⟩ := bounds d m k ell M hell hM₀
  let B : ℝ := Real.sqrt m * M
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hM₀
  refine ⟨C * B + 1, add_pos_of_nonneg_of_pos (mul_nonneg hC.le hB) zero_lt_one, ?_⟩
  intro A χ hA hAs hM hχ j β
  obtain ⟨hs, hp, hi, hm, heq⟩ := hχ j β
  have hjet := estimate A (flux A (affine j β)) 0 (χ j β) B hA hAs hM
    (fun i => ⟨affine_flux_smooth hAs i j β, affine_flux_jet representative hAs hM hM₀ i j β⟩)
    (zero_cellUnknown (d := d) (m := m)).1 (zero_cellJet hB) ⟨⟨hs, hp⟩, hi, hm⟩
    (fun x => by
      simp only [Pi.zero_apply, add_zero]
      exact sub_eq_zero.mp
        (((CellAffineReduction.proof d m A hAs j β).2 (χ j β) ⟨hs, hp⟩ x).symm.trans (heq x)))
  intro w hw x
  exact (hjet w hw x).trans (le_add_of_nonneg_right zero_le_one)

end BoundaryLayers
