/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Trace.Data
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Face cancellation and outward adjoint flux, SZ17 L580–585, L642–672 and AKMP L1030–1043,
L1598–1607 (with inward depth). Uses the argument in
BoundaryLayers/Proofs/Bdry/ExactGraphIdentityAndPlanarFactors/BdryFlatDirichletFactor.lean. -/

open Set
open scoped BigOperators Matrix ContDiff
noncomputable section
namespace BoundaryLayers
variable {d m : ℕ}

private theorem cell_layer_face_gradient {A : Coeff d m} {χ : Corrector d m}
    {V : CylinderCorrector d m} {n : Point d} (hχ : IsCorrector (adjoint A) χ)
    (hV : DirichletLayers A χ n V) (θ : Point d) (j k : Fin d) (β : Fin m) :
    derivCoord j (fun y => affine k β y + χ k β y) θ + liftDeriv n j (V k β) (θ, 0) =
      basis j k • basis β + n j •
        (fderiv ℝ (χ k β) θ n - fderiv ℝ (V k β) (θ, 0) (0, 1)) := by
  let v := V k β
  let P : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  have hv := (hV.2 k β).1
  have hχd := (hχ k β).1.differentiable (by simp) θ
  have hW := P.hasFDerivAt.add hχd.hasFDerivAt
  have hWder : derivCoord j (fun y => affine k β y + χ k β y) θ =
      basis j k • basis β + fderiv ℝ (χ k β) θ (basis j) := by
    unfold derivCoord
    rw [show fderiv ℝ (fun y => affine k β y + χ k β y) θ = _ from hW.fderiv]
    rfl
  let C := fderiv ℝ (χ k β) θ
  let D := fderiv ℝ v (θ, 0)
  obtain ⟨O, hO, hvO, hOd⟩ := hv.1.1
  have hvd : DifferentiableAt ℝ v (θ, 0) :=
    (hOd.contDiffAt (hO.mem_nhds (hvO (by simp [cylinder])))).differentiableAt (by simp)
  have htrace : ∀ w : Point d, D (w, 0) = -C w := by
    intro w
    have heq : (fun y => v (y, 0)) = fun y => -χ k β y := funext hv.2.2
    have hi : HasFDerivAt (fun y : Point d => (y, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ (Point d)).prod 0) θ :=
      (hasFDerivAt_id θ).prodMk (hasFDerivAt_const (0 : ℝ) θ)
    have hd := (hvd.hasFDerivAt.comp θ hi).fderiv
    change fderiv ℝ (fun y => v (y, 0)) θ = _ at hd
    have hc := hχd.hasFDerivAt.neg
    rw [heq, show fderiv ℝ (fun y => -χ k β y) θ = _ from hc.fderiv] at hd
    exact congrArg (fun L : Point d →L[ℝ] Value m => L w) hd.symm
  rw [hWder, liftDeriv]
  change basis j k • basis β + C (basis j) + D (project n (basis j), -n j) = _
  have hj : inner ℝ n (basis j) = n j := by
    rw [real_inner_comm]
    simp [basis, EuclideanSpace.inner_single_left]
  rw [show (project n (basis j), -n j) =
      (basis j, 0) - n j • (n, 0) - n j • (0, 1) by simp [project, hj],
    map_sub, map_sub, map_smul, map_smul, htrace, htrace, smul_neg, smul_sub]
  abel

public theorem TraceDirichletFluxIdentity.proof : TraceDirichletFluxIdentity.Stmt := by
  intro d m A χ V n θ hχ hV β
  classical
  let u := fun k γ => fderiv ℝ (χ k β) θ n γ -
    fderiv ℝ (V k β) (θ, 0) (0, 1) γ
  let G := fun j k γ => (derivCoord j (fun y => affine k β y + χ k β y) θ +
    liftDeriv n j (V k β) (θ, 0)) γ
  have hsum (j : Fin d) (γ : Fin m) :
      (∑ k, n k * G j k γ) = n j * normalSlope χ V n θ γ β := by
    have hd (k : Fin d) := cell_layer_face_gradient hχ hV θ j k β
    simp only [G]
    simp_rw [hd]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp only [normalSlope, Matrix.add_apply, Matrix.of_apply]
    change (∑ k, n k * (basis j k * basis β γ + n j * u k γ)) = _
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ k, n k * (basis j k * basis β γ)) = n j * basis β γ := by
      simp [basis, PiLp.single_apply, mul_ite]
    have hsecond : (∑ k, n k * (n j * u k γ)) = n j * ∑ k, n k * u k γ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hb : basis β γ = (1 : Block m) γ β := by
      simp [basis, PiLp.single_apply, Matrix.one_apply, eq_comm]
    rw [hfirst, hsecond, hb]
  have hface (k : Fin d) (α : Fin m) :
      (conormal (adjoint A) n (fun y => affine k β y + χ k β y) θ +
        traceFlux (adjoint A) n (V k β) θ) α =
      ∑ i, n i * ∑ j, ∑ γ, adjoint A θ i j α γ * G j k γ := by
    simp only [conormal, traceFlux, dataFaceFlux, liftFlux, flux, G, PiLp.add_apply,
      vec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, zero_smul, sub_zero, mul_add, Finset.sum_add_distrib]
  apply PiLp.ext
  intro α
  symm
  simp only [vec, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, hface, normalBlock, Matrix.mul_apply, Matrix.of_apply]
  calc
    _ = ∑ γ, ∑ i, ∑ j, (n i * adjoint A θ i j α γ) * (∑ k, n k * G j k γ) := by
      simp only [Finset.mul_sum]
      conv_rhs =>
        rw [Finset.sum_comm]
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      simp only [hsum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end BoundaryLayers
