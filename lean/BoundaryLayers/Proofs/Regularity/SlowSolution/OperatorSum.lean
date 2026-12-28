/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Equation

/-! Pass the constant-coefficient operator through the Fourier series. -/

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ} {J : Type*}

private def fluxEval (H : Tensor d m) (i : Fin d) (α : Fin m) :
    (Point d →L[ℝ] PhaseVec (Fin m)) →L[ℝ] ℂ :=
  ∑ j, ∑ β, (H i j α β : ℂ) •
    ((EuclideanSpace.proj β).restrictScalars ℝ).comp (ContinuousLinearMap.apply ℝ _ (basis j))

private theorem fluxEval_apply (H : Tensor d m) (i : Fin d) (α : Fin m)
    (D : Point d →L[ℝ] PhaseVec (Fin m)) :
    fluxEval H i α D = ∑ j, ∑ β, (H i j α β : ℂ) * D (basis j) β := by
  simp only [fluxEval, sum_apply, smul_apply, comp_apply, coe_restrictScalars',
    apply_apply, smul_eq_mul]
  rfl

public theorem hasSum_normalFlux {f : J → Point d → PhaseVec (Fin m)} {F : Point d → PhaseVec (Fin m)}
    {x : Point d} (h : HasSum (fun j => iteratedFDeriv ℝ 1 (f j) x) (iteratedFDeriv ℝ 1 F x))
    (H : Tensor d m) (n : Point d) (α : Fin m) :
    HasSum (fun j => phaseContract n (tensorMap H (complexGradient (f j) x)) α)
      (phaseContract n (tensorMap H (complexGradient F x)) α) := by
  have hD (i : Fin d) (j : Fin d) (β : Fin m) :
      HasSum (fun l => (n i : ℂ) * ((H i j α β : ℂ) * fderiv ℝ (f l) x (basis j) β))
        ((n i : ℂ) * ((H i j α β : ℂ) * fderiv ℝ F x (basis j) β)) := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Point d) (PhaseVec (Fin m))
      (fun _ => basis j)
    have ht := (((EuclideanSpace.proj β).restrictScalars ℝ).comp L).hasSum h
    change HasSum (fun l => (iteratedFDeriv ℝ 1 (f l) x (fun _ => basis j)) β)
      ((iteratedFDeriv ℝ 1 F x (fun _ => basis j)) β) at ht
    have hh := (ht.mul_left (H i j α β : ℂ)).mul_left (n i : ℂ)
    simpa only [iteratedFDeriv_one_apply] using hh
  have hs := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => hasSum_sum (s := Finset.univ) fun β _ => hD i j β
  change HasSum (fun l => ∑ i, (n i : ℂ) * ∑ j, ∑ β,
    (H i j α β : ℂ) * fderiv ℝ (f l) x (basis j) β)
    (∑ i, (n i : ℂ) * ∑ j, ∑ β, (H i j α β : ℂ) * fderiv ℝ F x (basis j) β)
  simp only [Finset.mul_sum]
  exact hs

private theorem div_component (H : Tensor d m) {f : Point d → PhaseVec (Fin m)}
    (hf : ContDiff ℝ ∞ f) (x : Point d) (α : Fin m) :
    complexDivergence (fun y => tensorMap H (complexGradient f y)) x α =
      ∑ i, ∑ j, ∑ β, (H i j α β : ℂ) *
        (iteratedFDeriv ℝ 2 f x ![basis i, basis j]) β := by
  change ∑ i, fderiv ℝ (fun y => tensorMap H (complexGradient f y) (i, α)) x (basis i) = _
  apply Finset.sum_congr rfl
  intro i _
  have heq : (fun y => tensorMap H (complexGradient f y) (i, α)) =
      fluxEval H i α ∘ fderiv ℝ f := by
    funext y
    rw [Function.comp_apply, fluxEval_apply]
    rfl
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [heq, ((fluxEval H i α).hasFDerivAt.comp x
    ((hdf.differentiable (by simp) x).hasFDerivAt)).fderiv,
    comp_apply, fluxEval_apply]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

public theorem hasSum_divergence {f : J → Point d → PhaseVec (Fin m)} {F : Point d → PhaseVec (Fin m)}
    {x : Point d} (h : HasSum (fun j => iteratedFDeriv ℝ 2 (f j) x) (iteratedFDeriv ℝ 2 F x))
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hF : ContDiff ℝ ∞ F)
    (H : Tensor d m) (α : Fin m) :
    HasSum (fun j => complexDivergence (fun y => tensorMap H (complexGradient (f j) y)) x α)
      (complexDivergence (fun y => tensorMap H (complexGradient F y)) x α) := by
  simp_rw [div_component H (hf _) x α, div_component H hF x α]
  refine hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => hasSum_sum (s := Finset.univ) fun β _ => ?_
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Point d) (PhaseVec (Fin m))
    ![basis i, basis j]
  have ht := (((EuclideanSpace.proj β).restrictScalars ℝ).comp L).hasSum h
  exact ht.mul_left (H i j α β : ℂ)

end BoundaryLayers.SlowSolutionProof
